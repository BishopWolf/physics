// gr_vulkan.c — minimal Vulkan compute host for general-relativity tensor
// contractions.  Dispatches shaders/tensor.comp over a lattice of spacetime
// points, reports the maximum |Ricci|, |R| and |G| it finds, and checks the
// closed forms proved in Physlib: Schwarzschild-de Sitter curvature against
// Lambda, Kerr vacuum, and the Reissner-Nordstrom Einstein-Maxwell equations.
//
// Build:  make
// Run:    ./gr_vulkan shaders/tensor.comp.spv
//
// Requires libvulkan (runtime picks the ICD, e.g. RADV on AMD).

#include <vulkan/vulkan.h>

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(x)                                                              \
    do {                                                                      \
        VkResult r_ = (x);                                                    \
        if (r_ != VK_SUCCESS) {                                               \
            fprintf(stderr, "VkResult %d at %s:%d\n", (int)r_, __FILE__,      \
                    __LINE__);                                                \
            exit(2);                                                          \
        }                                                                     \
    } while (0)

typedef struct {
    int   metricId;
    float massM;
    float lambdaC;
    float h;
    float lo[4];
    float stepv[4];
    int   grid[4];
} PushParams;

static VkInstance            gInstance;
static VkPhysicalDevice      gPhys;
static VkDevice              gDev;
static VkQueue               gQueue;
static VkCommandPool         gPool;
static VkBuffer              gBuf;
static VkDeviceMemory        gMem;
static VkDescriptorSetLayout gDsl;
static VkDescriptorPool      gDpool;
static VkDescriptorSet       gDset;
static VkPipelineLayout      gPl;
static VkPipeline            gPipe;

static uint32_t computeQueueFamily(VkPhysicalDevice pd)
{
    uint32_t n = 0;
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &n, NULL);
    VkQueueFamilyProperties *q = calloc(n, sizeof *q);
    vkGetPhysicalDeviceQueueFamilyProperties(pd, &n, q);
    uint32_t idx = UINT32_MAX;
    for (uint32_t i = 0; i < n; ++i) {
        if (q[i].queueFlags & VK_QUEUE_COMPUTE_BIT) {
            idx = i;
            break;
        }
    }
    free(q);
    return idx;
}

static uint32_t findMemoryType(uint32_t bits, VkMemoryPropertyFlags want)
{
    VkPhysicalDeviceMemoryProperties mp;
    vkGetPhysicalDeviceMemoryProperties(gPhys, &mp);
    for (uint32_t i = 0; i < mp.memoryTypeCount; ++i) {
        if ((bits & (1u << i)) &&
            (mp.memoryTypes[i].propertyFlags & want) == want) {
            return i;
        }
    }
    fprintf(stderr, "no host-visible coherent memory type\n");
    exit(2);
}

static void pickDevice(void)
{
    uint32_t n = 0;
    CHECK(vkEnumeratePhysicalDevices(gInstance, &n, NULL));
    if (n == 0) {
        fprintf(stderr, "no Vulkan physical device\n");
        exit(2);
    }
    VkPhysicalDevice *pds = calloc(n, sizeof *pds);
    CHECK(vkEnumeratePhysicalDevices(gInstance, &n, pds));

    int best = -1, bestScore = -1;
    for (uint32_t i = 0; i < n; ++i) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(pds[i], &p);
        if (computeQueueFamily(pds[i]) == UINT32_MAX)
            continue;
        int score = (p.deviceType == VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) ? 2 : 1;
        if (score > bestScore) {
            bestScore = score;
            best = (int)i;
            VkPhysicalDeviceProperties props;
            vkGetPhysicalDeviceProperties(pds[best], &props);
            printf("device: %s  (Vulkan %u.%u.%u)\n", props.deviceName,
                   VK_VERSION_MAJOR(props.apiVersion),
                   VK_VERSION_MINOR(props.apiVersion),
                   VK_VERSION_PATCH(props.apiVersion));
        }
    }
    if (best < 0) {
        fprintf(stderr, "no compute-capable Vulkan device\n");
        exit(2);
    }
    gPhys = pds[best];
    free(pds);
}

static VkShaderModule loadShader(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "cannot open %s (run make first)\n", path);
        exit(2);
    }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) {
        fprintf(stderr, "empty shader %s\n", path);
        exit(2);
    }
    void *code = malloc((size_t)sz);
    if (fread(code, 1, (size_t)sz, f) != (size_t)sz) {
        fprintf(stderr, "short read on %s\n", path);
        exit(2);
    }
    fclose(f);

    VkShaderModuleCreateInfo ci = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO};
    ci.codeSize = (size_t)sz;
    ci.pCode    = (const uint32_t *)code;
    VkShaderModule m;
    CHECK(vkCreateShaderModule(gDev, &ci, NULL, &m));
    free(code);
    return m;
}

typedef struct {
    int         id;
    const char *name;
    float       M;
    float       Lambda;
    double      tol;
    float       lo[4];
    float       stepv[4];
} Case;

// ---------------------------------------------------------------------------
// Lattice helpers for the contracted Bianchi identity div_a G^{ab} = 0.
// The emitted Einstein tensor is sampled on the lattice, so its divergence is
// taken with second-order differences there and the connection is recovered
// from differences of the emitted metric.  Since the residual |G| of a vacuum
// solution is already roundoff small, the connection enters only at second
// order in the lattice step and does not set the measured value.
// ---------------------------------------------------------------------------
static uint32_t flat_of(const int gr[4], const int ix[4])
{
    return (uint32_t)(ix[0] + gr[0] * (ix[1] + gr[1] * (ix[2] + gr[2] * ix[3])));
}

// d/dx^ax of component `off` at lattice node ix: central inside, one-sided
// (second order) on the faces.  All lattice extents are at least three.
static double field_deriv(const double *d, size_t stride, const int gr[4],
                          const int ix[4], int ax, int off, double h)
{
    int    n = gr[ax];
    int    i = ix[ax];
    int    a[4];
    for (int k = 0; k < 4; ++k) a[k] = ix[k];

    double f0 = d[(size_t)flat_of(gr, a) * stride + off];
    if (i > 0 && i + 1 < n) {
        a[ax] = i - 1;
        double fm = d[(size_t)flat_of(gr, a) * stride + off];
        a[ax] = i + 1;
        double fp = d[(size_t)flat_of(gr, a) * stride + off];
        return (fp - fm) / (2.0 * h);
    }
    if (i == 0) {
        a[ax] = 1;
        double f1 = d[(size_t)flat_of(gr, a) * stride + off];
        a[ax] = 2;
        double f2 = d[(size_t)flat_of(gr, a) * stride + off];
        return (-3.0 * f0 + 4.0 * f1 - f2) / (2.0 * h);
    }
    a[ax] = n - 2;
    double f1 = d[(size_t)flat_of(gr, a) * stride + off];
    a[ax] = n - 3;
    double f2 = d[(size_t)flat_of(gr, a) * stride + off];
    return (3.0 * f0 - 4.0 * f1 + f2) / (2.0 * h);
}

// Gauss-Jordan inverse of a row-major 4x4; returns 0 if it is singular.
static int invert4(const double m[16], double inv[16])
{
    double a[4][8];
    for (int r = 0; r < 4; ++r) {
        for (int c = 0; c < 4; ++c) a[r][c] = m[4 * r + c];
        for (int c = 0; c < 4; ++c) a[r][4 + c] = (r == c) ? 1.0 : 0.0;
    }
    for (int c = 0; c < 4; ++c) {
        int piv = c;
        for (int r = c + 1; r < 4; ++r)
            if (fabs(a[r][c]) > fabs(a[piv][c])) piv = r;
        if (a[piv][c] == 0.0) return 0;
        if (piv != c)
            for (int k = 0; k < 8; ++k) {
                double t = a[c][k]; a[c][k] = a[piv][k]; a[piv][k] = t;
            }
        double pv = a[c][c];
        for (int k = 0; k < 8; ++k) a[c][k] /= pv;
        for (int r = 0; r < 4; ++r) {
            if (r == c) continue;
            double f = a[r][c];
            if (f == 0.0) continue;
            for (int k = 0; k < 8; ++k) a[r][k] -= f * a[c][k];
        }
    }
    for (int r = 0; r < 4; ++r)
        for (int c = 0; c < 4; ++c) inv[4 * r + c] = a[r][4 + c];
    return 1;
}

// One symbol of a connection stored as C[16 k + 4 i + j] = Gamma^k_{ij}.
static double ch(const double *C, int k, int i, int j)
{
    return C[16 * k + 4 * i + j];
}

// An analytic copy of the synchronous metrics of the shader (ids 0, 5, 7, 8,
// 9, 10).  The decomposition check below differentiates this copy on the host,
// so that its residuals are limited by the difference step and not by the
// lattice.  Returns 0 for a metric that is not synchronous.
static int metric_host(int id, double mm, double lc, const double x[4], double g[16])
{
    for (int i = 0; i < 16; ++i) g[i] = 0.0;
    double t  = x[0];
    double rr = x[1];
    double sth = sin(x[2]);
    double s2 = sth * sth;
    if (id == 0) {
        g[0] = -1.0; g[5] = 1.0; g[10] = 1.0; g[15] = 1.0;
        return 1;
    }
    if (id == 5) {
        double a = 1.0 + mm * t + t * t;
        double k = lc;
        g[0]  = -1.0;
        g[5]  = a * a / (1.0 - k * rr * rr);
        g[10] = a * a * rr * rr;
        g[15] = a * a * rr * rr * s2;
        return 1;
    }
    if (id == 7) {
        double a = 1.0 + mm * t + t * t;
        g[0] = -1.0; g[5] = a * a; g[10] = a * a; g[15] = a * a;
        return 1;
    }
    if (id == 8) {
        double a = 1.0 + t;
        g[0]  = -1.0;
        g[5]  = a * a / (1.0 + rr * rr);
        g[10] = a * a * rr * rr;
        g[15] = a * a * rr * rr * s2;
        return 1;
    }
    if (id == 9) {
        double cb = cbrt(1.0 + t);
        g[0] = -1.0;
        g[5] = 1.0 / (cb * cb);
        g[10] = cb * cb * cb * cb;
        g[15] = cb * cb * cb * cb;
        return 1;
    }
    if (id == 10) {
        double w = 1.0 + rr;
        double s4 = w * w * w * w;
        g[0] = -1.0; g[5] = s4; g[10] = s4; g[15] = s4;
        return 1;
    }
    return 0;
}

// The Levi-Civita symbols of a metric and its chart derivatives.
static void christoffel_from(const double g[16], const double dg[4][16],
                             double C[64])
{
    double gi[16];
    if (!invert4(g, gi)) {
        for (int k = 0; k < 64; ++k) C[k] = 0.0;
        return;
    }
    for (int k = 0; k < 4; ++k)
    for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j) {
        double sum = 0.0;
        for (int l = 0; l < 4; ++l)
            sum += gi[4 * k + l] * (dg[i][4 * j + l] + dg[j][4 * i + l]
                                    - dg[l][4 * i + j]);
        C[16 * k + 4 * i + j] = 0.5 * sum;
    }
}

static void dmetric_host(int id, double mm, double lc, const double x[4],
                         double h, double dg[4][16])
{
    for (int mu = 0; mu < 4; ++mu) {
        double xp[4] = {x[0], x[1], x[2], x[3]};
        double xm[4] = {x[0], x[1], x[2], x[3]};
        xp[mu] += h;
        xm[mu] -= h;
        double gp[16], gm[16];
        metric_host(id, mm, lc, xp, gp);
        metric_host(id, mm, lc, xm, gm);
        for (int ab = 0; ab < 16; ++ab)
            dg[mu][ab] = (gp[ab] - gm[ab]) / (2.0 * h);
    }
}

static int christoffel_host(int id, double mm, double lc, const double x[4],
                            double h, double C[64])
{
    double g[16], dg[4][16];
    if (!metric_host(id, mm, lc, x, g)) return 0;
    dmetric_host(id, mm, lc, x, h, dg);
    christoffel_from(g, dg, C);
    return 1;
}

int main(int argc, char **argv)
{
    const char *spv = (argc > 1) ? argv[1] : "shaders/tensor.comp.spv";

    const int G[4]     = {3, 4, 3, 3};
    const uint32_t total = (uint32_t)G[0] * (uint32_t)G[1] * (uint32_t)G[2] *
                           (uint32_t)G[3];
    const int    STRIDE  = 96;
    const size_t bufSize = (size_t)total * STRIDE * sizeof(double);

    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO};
    app.pApplicationName = "gr-tensor-vulkan";
    app.applicationVersion = 1;
    app.apiVersion = VK_API_VERSION_1_2;

    VkInstanceCreateInfo ici = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO};
    ici.pApplicationInfo = &app;
    CHECK(vkCreateInstance(&ici, NULL, &gInstance));

    pickDevice();

    uint32_t qf = computeQueueFamily(gPhys);
    float prio = 1.0f;
    VkDeviceQueueCreateInfo qci = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO};
    qci.queueFamilyIndex = qf;
    qci.queueCount = 1;
    qci.pQueuePriorities = &prio;

    VkPhysicalDeviceFeatures feats;
    vkGetPhysicalDeviceFeatures(gPhys, &feats);
    if (!feats.shaderFloat64) {
        fprintf(stderr, "this device does not support shaderFloat64, which "
                        "tensor.comp needs for double precision\n");
        exit(2);
    }
    VkPhysicalDeviceFeatures enable = {0};
    enable.shaderFloat64 = VK_TRUE;

    VkDeviceCreateInfo dci = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO};
    dci.queueCreateInfoCount = 1;
    dci.pQueueCreateInfos = &qci;
    dci.pEnabledFeatures = &enable;
    CHECK(vkCreateDevice(gPhys, &dci, NULL, &gDev));
    vkGetDeviceQueue(gDev, qf, 0, &gQueue);

    VkCommandPoolCreateInfo pci = {VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO};
    pci.queueFamilyIndex = qf;
    pci.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
    CHECK(vkCreateCommandPool(gDev, &pci, NULL, &gPool));

    VkBufferCreateInfo bci = {VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO};
    bci.size = bufSize;
    bci.usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    bci.sharingMode = VK_SHARING_MODE_EXCLUSIVE;
    CHECK(vkCreateBuffer(gDev, &bci, NULL, &gBuf));

    VkMemoryRequirements mr;
    vkGetBufferMemoryRequirements(gDev, gBuf, &mr);
    VkMemoryAllocateInfo mai = {VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO};
    mai.allocationSize = mr.size;
    mai.memoryTypeIndex =
        findMemoryType(mr.memoryTypeBits, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT |
                                             VK_MEMORY_PROPERTY_HOST_COHERENT_BIT);
    CHECK(vkAllocateMemory(gDev, &mai, NULL, &gMem));
    CHECK(vkBindBufferMemory(gDev, gBuf, gMem, 0));

    VkDescriptorSetLayoutBinding bind = {0};
    bind.binding = 0;
    bind.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    bind.descriptorCount = 1;
    bind.stageFlags = VK_SHADER_STAGE_COMPUTE_BIT;

    VkDescriptorSetLayoutCreateInfo dlci = {
        VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO};
    dlci.bindingCount = 1;
    dlci.pBindings = &bind;
    CHECK(vkCreateDescriptorSetLayout(gDev, &dlci, NULL, &gDsl));

    VkDescriptorPoolSize ps = {VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, 1};
    VkDescriptorPoolCreateInfo dpci = {
        VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO};
    dpci.maxSets = 1;
    dpci.poolSizeCount = 1;
    dpci.pPoolSizes = &ps;
    CHECK(vkCreateDescriptorPool(gDev, &dpci, NULL, &gDpool));

    VkDescriptorSetAllocateInfo dsai = {
        VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO};
    dsai.descriptorPool = gDpool;
    dsai.descriptorSetCount = 1;
    dsai.pSetLayouts = &gDsl;
    CHECK(vkAllocateDescriptorSets(gDev, &dsai, &gDset));

    VkDescriptorBufferInfo dbi = {gBuf, 0, VK_WHOLE_SIZE};
    VkWriteDescriptorSet w = {VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET};
    w.dstSet = gDset;
    w.dstBinding = 0;
    w.descriptorCount = 1;
    w.descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    w.pBufferInfo = &dbi;
    vkUpdateDescriptorSets(gDev, 1, &w, 0, NULL);

    VkPushConstantRange pcr = {VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof(PushParams)};
    VkPipelineLayoutCreateInfo plci = {
        VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO};
    plci.setLayoutCount = 1;
    plci.pSetLayouts = &gDsl;
    plci.pushConstantRangeCount = 1;
    plci.pPushConstantRanges = &pcr;
    CHECK(vkCreatePipelineLayout(gDev, &plci, NULL, &gPl));

    VkShaderModule sm = loadShader(spv);
    VkComputePipelineCreateInfo cpci = {
        VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO};
    cpci.stage.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO;
    cpci.stage.stage = VK_SHADER_STAGE_COMPUTE_BIT;
    cpci.stage.module = sm;
    cpci.stage.pName = "main";
    cpci.layout = gPl;
    CHECK(vkCreateComputePipelines(gDev, VK_NULL_HANDLE, 1, &cpci, NULL, &gPipe));
    vkDestroyShaderModule(gDev, sm, NULL);

    const Case cases[] = {
        {0, "Minkowski (flat)", 1.0f, 0.0f, 1e-6,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {1, "Schwarzschild (vacuum)", 1.0f, 0.0f, 1e-6,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {2, "Schwarzschild-de Sitter", 1.0f, 0.1f, 1e-6,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {3, "Kerr (a = 0.5, vacuum)", 1.0f, 0.5f, 1e-5,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {4, "Reissner-Nordstrom (Q = 0.5)", 1.0f, 0.5f, 1e-6,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {5, "FLRW (a = 1 + Ht + t^2, k = 0.3)", 1.0f, 0.3f, 1e-5,
         {0.0f, 0.5f, 0.5f, 0.3f}, {0.1f, 0.12f, 0.2f, 0.2f}},
        {5, "FLRW (a = 1 + Ht + t^2, k = 0)", 1.0f, 0.0f, 1e-5,
         {0.0f, 0.5f, 0.5f, 0.3f}, {0.1f, 0.12f, 0.2f, 0.2f}},
        {9, "Kasner (Bianchi I, p = (-1/3, 2/3, 2/3))", 1.0f, 0.0f, 1e-5,
         {0.0f, 0.5f, 0.5f, 0.3f}, {0.1f, 0.12f, 0.2f, 0.2f}},
        {10, "Conformally flat planar slice (h = (1+r)^4 delta)", 1.0f, 0.0f, 1e-5,
         {0.0f, 0.0f, 0.3f, 0.2f}, {0.1f, 0.1f, 0.2f, 0.2f}},
        {8, "Vacuum FLRW (Milne, a = 1 + t, k = -1)", 1.0f, 0.0f, 1e-5,
         {0.0f, 0.5f, 0.5f, 0.3f}, {0.1f, 0.12f, 0.2f, 0.2f}},
        {7, "FLRW flat Cartesian ADM (h = a^2 delta)", 1.0f, 0.0f, 1e-5,
         {0.0f, 0.5f, 0.5f, 0.3f}, {0.1f, 0.12f, 0.2f, 0.2f}},
        {6, "Interior Schwarzschild (Rc = 5, Ra = 4)", 5.0f, 4.0f, 1e-5,
         {0.0f, 1.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
        {1, "Schwarzschild (M = 2, vacuum)", 2.0f, 0.0f, 1e-6,
         {0.0f, 5.0f, 0.5f, 0.3f}, {0.1f, 0.25f, 0.2f, 0.2f}},
        {2, "Schwarzschild-de Sitter (Lambda = -0.05)", 1.0f, -0.05f, 1e-6,
         {0.0f, 3.0f, 0.5f, 0.3f}, {0.1f, 0.15f, 0.2f, 0.2f}},
    };

    int failures = 0;
    printf("\n%u lattice points per case, stride %d doubles\n\n", total, STRIDE);

    for (size_t c = 0; c < sizeof cases / sizeof cases[0]; ++c) {
        PushParams P;
        memset(&P, 0, sizeof P);
        P.metricId = cases[c].id;
        P.massM    = cases[c].M;
        P.lambdaC  = cases[c].Lambda;
        P.h        = 1e-4f;
        for (int k = 0; k < 4; ++k) {
            P.lo[k] = cases[c].lo[k];
            P.stepv[k] = cases[c].stepv[k];
        }
        for (int k = 0; k < 4; ++k)
            P.grid[k] = G[k];

        VkCommandBufferAllocateInfo cbai = {
            VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO};
        cbai.commandPool = gPool;
        cbai.level = VK_COMMAND_BUFFER_LEVEL_PRIMARY;
        cbai.commandBufferCount = 1;
        VkCommandBuffer cb;
        CHECK(vkAllocateCommandBuffers(gDev, &cbai, &cb));

        VkCommandBufferBeginInfo cbbi = {
            VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
        cbbi.flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT;
        CHECK(vkBeginCommandBuffer(cb, &cbbi));
        vkCmdBindPipeline(cb, VK_PIPELINE_BIND_POINT_COMPUTE, gPipe);
        vkCmdBindDescriptorSets(cb, VK_PIPELINE_BIND_POINT_COMPUTE, gPl, 0, 1,
                                &gDset, 0, NULL);
        vkCmdPushConstants(cb, gPl, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof P, &P);
        vkCmdDispatch(cb, (total + 63u) / 64u, 1, 1);

        VkMemoryBarrier mb = {VK_STRUCTURE_TYPE_MEMORY_BARRIER};
        mb.srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT;
        mb.dstAccessMask = VK_ACCESS_HOST_READ_BIT;
        vkCmdPipelineBarrier(cb, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                             VK_PIPELINE_STAGE_HOST_BIT, 0, 1, &mb, 0, NULL, 0,
                             NULL);
        CHECK(vkEndCommandBuffer(cb));

        VkSubmitInfo si = {VK_STRUCTURE_TYPE_SUBMIT_INFO};
        si.commandBufferCount = 1;
        si.pCommandBuffers = &cb;
        CHECK(vkQueueSubmit(gQueue, 1, &si, VK_NULL_HANDLE));
        CHECK(vkQueueWaitIdle(gQueue));
        vkFreeCommandBuffers(gDev, gPool, 1, &cb);

        void *mapped;
        CHECK(vkMapMemory(gDev, gMem, 0, bufSize, 0, &mapped));
        const double *d = mapped;

        double maxRic = 0.0, maxR = 0.0, maxG = 0.0, maxDev = 0.0;
        double maxKrel = 0.0, maxEdev = 0.0, maxRtr = 0.0;
        double maxRtt = 0.0, maxRrr = 0.0, maxRtp = 0.0;
        double maxKsds = 0.0, maxRicFrame = 0.0, maxMaxwell = 0.0;
        double maxFlrw = 0.0, maxInterior = 0.0, maxAdm = 0.0;
        double maxAdmCurved = 0.0, maxMilne = 0.0, maxKasner = 0.0, maxKasnerFlow = 0.0;
        double maxPlanar = 0.0;
        double maxKerrK = 0.0, maxRnK = 0.0, maxDivG = 0.0;
        double maxBdev = 0.0, maxRnFrame = 0.0;
        double maxKerrW = 0.0, maxKerrB = 0.0, maxKerrOrtho = 0.0;
        double maxKerrP2 = 0.0;
        double maxGauss = 0.0, maxCodazzi = 0.0, maxSpBlock = 0.0;
        double maxMixed = 0.0, maxTT = 0.0, maxAdapted = 0.0;
        double maxScalar = 0.0;
        const double gcTol = 1e-5;
        const double gh = 1e-4;
        const double PI = 3.14159265358979323846;
        const double kTol = 1e-6;
        const double eTol = 1e-6;
        const double divTol = 1e-6;
        const double divRnTol = 5e-4;
        for (uint32_t p = 0; p < total; ++p) {
            const double *o   = d + (size_t)p * STRIDE;
            const double *g   = o;
            const double *ric = o + 16;
            double        R   = o[32];
            const double *Gm  = o + 33;

            for (int i = 0; i < 16; ++i) {
                double ric_i = ric[i];
                double g_i   = g[i];
                if (fabs(ric_i) > maxRic) maxRic = fabs(ric_i);
                if (fabs((double)Gm[i]) > maxG) maxG = fabs((double)Gm[i]);
                if (cases[c].id <= 2) {
                    double expect =
                        (cases[c].id == 2) ? (double)cases[c].Lambda * g_i : 0.0;
                    double dev = fabs(ric_i - expect);
                    if (dev > maxDev) maxDev = dev;
                }
            }
            // The frame statement proved in Lean: Ric = Lambda eta in the
            // orthonormal frame.  The metric is diagonal, so the frame
            // component is Ric_ab / sqrt(|g_aa g_bb|), which must be
            // Lambda * diag(-1, 1, 1, 1).  At Lambda = 0 this is the vanishing
            // of the Schwarzschild frame Ricci tensor.
            if (cases[c].id <= 2) {
                double eta[16] = {0};
                double L       = (double)cases[c].Lambda;
                eta[0] = -1.0; eta[5] = 1.0; eta[10] = 1.0; eta[15] = 1.0;
                for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    double sa   = sqrt(fabs(g[5 * a]));
                    double sb   = sqrt(fabs(g[5 * b]));
                    double ricf = ric[4 * a + b] / (sa * sb);
                    double dev  = fabs(ricf - L * eta[4 * a + b]);
                    if (dev > maxRicFrame) maxRicFrame = dev;
                }
            }
            if (fabs(R) > maxR) maxR = fabs(R);

            // Kretschmann and the Riemann components proved in Lean: the
            // Schwarzschild-de Sitter forms with general Lambda, of which
            // Schwarzschild is the Lambda = 0 special case.
            if (cases[c].id == 1 || cases[c].id == 2) {
                int    i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double M  = (double)cases[c].M;
                double L  = (double)cases[c].Lambda;
                double r2 = rr * rr;
                double ff = 1.0 - 2.0 * M / rr - L * r2 / 3.0;
                double s2 = g[15] / g[10];   // sin^2 theta = g_phiphi/g_thetatheta
                double dev;

                if (cases[c].id == 1) {
                    double K    = o[49];
                    double kexp = 48.0 * M * M / (r2 * r2 * r2);
                    double krel = fabs(K - kexp) / kexp;
                    if (krel > maxKrel) maxKrel = krel;
                }
                if (cases[c].id == 2) {
                    // De Sitter lifts the Weyl invariant by the trace part:
                    // K = 48M^2/r^6 + (8/3) Lambda^2.
                    double K    = o[49];
                    double kexp = 48.0 * M * M / (r2 * r2 * r2)
                                  + (8.0 / 3.0) * L * L;
                    double krel = fabs(K - kexp) / kexp;
                    if (krel > maxKsds) maxKsds = krel;
                }

                // R^t_rtr = (2M/r^3 + Lambda/3)/f  (riemann_t_rtr_sds)
                dev = fabs(o[66] - (2.0 * M / (r2 * rr) + L / 3.0) / ff);
                if (dev > maxRtr) maxRtr = dev;

                // R^t_thetatheta = R^r_thetar = Lambda r^2/3 - M/r
                dev = fabs(o[67] - (L * r2 / 3.0 - M / rr));
                if (dev > maxRtt) maxRtt = dev;
                dev = fabs(o[68] - (L * r2 / 3.0 - M / rr));
                if (dev > maxRrr) maxRrr = dev;

                // R^theta_phitheta = (2M/r + Lambda r^2/3) sin^2 theta
                dev = fabs(o[69] - (2.0 * M / rr + L * r2 / 3.0) * s2);
                if (dev > maxRtp) maxRtp = dev;

                // Weyl electric part in the orthonormal frame.  Lambda is
                // trace and is removed by the Weyl projection, so Schwarzschild
                // and Schwarzschild-de Sitter have the same eigenvalues
                // diag(0, -2k, k, k) with k = M/r^3.
                const double *E = o + 50;
                double kk = M / (r2 * rr);
                double wexp[16] = {0};
                wexp[5]  = -2.0 * kk;
                wexp[10] = kk;
                wexp[15] = kk;
                for (int i = 0; i < 16; ++i) {
                    dev = fabs(E[i] - wexp[i]);
                    if (dev > maxEdev) maxEdev = dev;
                }
            }

            // Reissner-Nordstrom: G_ij = 8 pi T_ij for the Maxwell field
            // F_01 = -Q/r^2 (einsteinOf_rn_eq_maxwell).  The metric is diagonal,
            // so 8 pi T = diag(Q^2 f/r^4, -Q^2/(f r^4), Q^2/r^2,
            // Q^2 sin^2 theta/r^2).
            if (cases[c].id == 4) {
                int    i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double M  = (double)cases[c].M;
                double q  = (double)cases[c].Lambda;
                double q2 = q * q;
                double r4 = rr * rr * rr * rr;
                double ff = 1.0 - 2.0 * M / rr + q2 / (rr * rr);
                double s2 = g[15] / g[10];
                double expect[16] = {0};
                expect[0]  = q2 * ff / r4;
                expect[5]  = -q2 / (ff * r4);
                expect[10] = q2 / (rr * rr);
                expect[15] = q2 * s2 / (rr * rr);
                for (int i = 0; i < 16; ++i) {
                    double dev = fabs(Gm[i] - expect[i]);
                    if (dev > maxMaxwell) maxMaxwell = dev;
                }
            }

            // Kerr in its own orthonormal frame.  The frame must be
            // orthonormal, the rotating magnetic part must not vanish, and the
            // type-D identity E_ab E^ab - B_ab B^ab = C_abcd C^abcd / 8 ties the
            // frame Weyl tensor to the coordinate Kretschmann scalar.
            if (cases[c].id == 3) {
                const double *E = o + 50;
                const double *Bw = o + 79;
                // The Weyl scalar of Kerr in this frame is
                //   Psi_2 = -M/(r - i a cos theta)^3,
                // and the frame components are E = diag(0, 2Re, -Re, -Re) and
                // B = diag(0, -2Im, Im, Im); at a = 0 this is the Schwarzschild
                // electric part diag(0, -2M/r^3, M/r^3, M/r^3) with B = 0.
                int    k1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                int    k2 = (int)((p / ((uint32_t)G[0] * (uint32_t)G[1]))
                                  % (uint32_t)G[2]);
                double rk = (double)P.lo[1] + (double)k1 * (double)P.stepv[1];
                double tk = (double)P.lo[2] + (double)k2 * (double)P.stepv[2];
                double Mk = (double)cases[c].M;
                double ak = (double)cases[c].Lambda;
                double zr = rk;
                double zi = -ak * cos(tk);
                double x2 = zr * zr - zi * zi, y2 = 2.0 * zr * zi;
                double x3 = x2 * zr - y2 * zi, y3 = x2 * zi + y2 * zr;
                double den = x3 * x3 + y3 * y3;
                double pRe = -Mk * x3 / den;
                double pIm = Mk * y3 / den;
                double e2[16] = {0};
                e2[5] = 2.0 * pRe; e2[10] = -pRe; e2[15] = -pRe;
                double b2[16] = {0};
                b2[5] = -2.0 * pIm; b2[10] = pIm; b2[15] = pIm;
                for (int i = 0; i < 16; ++i) {
                    double d1 = fabs(E[i] - e2[i]);
                    double d2 = fabs(Bw[i] - b2[i]);
                    if (d1 > maxKerrP2) maxKerrP2 = d1;
                    if (d2 > maxKerrP2) maxKerrP2 = d2;
                }
                double eta[16] = {0};
                eta[0] = -1.0; eta[5] = 1.0; eta[10] = 1.0; eta[15] = 1.0;
                double ee = 0.0, bb = 0.0;
                for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    ee += E[4 * a + b] * E[4 * a + b] * eta[4 * a + a] * eta[4 * b + b];
                    bb += Bw[4 * a + b] * Bw[4 * a + b] * eta[4 * a + a] * eta[4 * b + b];
                    if (fabs(Bw[4 * a + b]) > maxKerrB) maxKerrB = fabs(Bw[4 * a + b]);
                }
                double dev = fabs(ee - bb - o[49] / 8.0);
                if (dev > maxKerrW) maxKerrW = dev;
                if (fabs(o[95]) > maxKerrOrtho) maxKerrOrtho = fabs(o[95]);
            }

            // Magnetic part of the Weyl tensor: the orthonormal frame of a
            // diagonal metric is the normalised coordinate frame, and every
            // metric here except Kerr is static or spherically symmetric, so
            // B_ab must vanish.  For Reissner-Nordstrom the frame Ricci tensor
            // is 8 pi T = diag(Q^2/r^4, -Q^2/r^4, Q^2/r^4, Q^2/r^4), which
            // extends the frame-Ricci statement from the diagonal static cases
            // to a charged one.
            if (cases[c].id != 3) {
                const double *Bw = o + 79;
                for (int i = 0; i < 16; ++i) {
                    double dev = fabs(Bw[i]);
                    if (dev > maxBdev) maxBdev = dev;
                }
            }
            if (cases[c].id == 4) {
                int    i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double q2 = (double)cases[c].Lambda * (double)cases[c].Lambda;
                double r4 = rr * rr * rr * rr;
                double efr[16] = {0};
                efr[0]  =  q2 / r4;
                efr[5]  = -q2 / r4;
                efr[10] =  q2 / r4;
                efr[15] =  q2 / r4;
                for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    double sa  = sqrt(fabs(g[5 * a]));
                    double sb  = sqrt(fabs(g[5 * b]));
                    double dev = fabs(ric[4 * a + b] / (sa * sb) - efr[4 * a + b]);
                    if (dev > maxRnFrame) maxRnFrame = dev;
                }
            }

            // Kerr Kretschmann scalar: for the Boyer-Lindquist metric
            //   K = 48 M^2 (r^6 - 15 a^2 r^4 c^2 + 15 a^4 r^2 c^4 - a^6 c^6) / Sigma^6,
            // with c = cos theta and Sigma = r^2 + a^2 c^2.  This exercises the
            // full Riemann tensor of a non-diagonal metric, not just its trace.
            if (cases[c].id == 3) {
                int    i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                int    i2 = (int)((p / ((uint32_t)G[0] * (uint32_t)G[1]))
                                  % (uint32_t)G[2]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double th = (double)P.lo[2] + (double)i2 * (double)P.stepv[2];
                double M  = (double)cases[c].M;
                double a  = (double)cases[c].Lambda;
                double c2 = cos(th) * cos(th);
                double r2 = rr * rr;
                double a2 = a * a;
                double sig = r2 + a2 * c2;
                double sig6 = sig * sig * sig * sig * sig * sig;
                double num = r2 * r2 * r2
                           - 15.0 * a2 * r2 * r2 * c2
                           + 15.0 * a2 * a2 * r2 * c2 * c2
                           - a2 * a2 * a2 * c2 * c2 * c2;
                double kexp = 48.0 * M * M * num / sig6;
                double krel = fabs(o[49] - kexp) / fabs(kexp);
                if (krel > maxKerrK) maxKerrK = krel;

            }

            // Reissner-Nordstrom Kretschmann scalar:
            //   K = 48 M^2/r^6 - 96 M Q^2/r^7 + 56 Q^4/r^8.
            // The metric is spherically symmetric, so this also checks the
            // angular components of the Riemann tensor.
            if (cases[c].id == 4) {
                int    i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double M  = (double)cases[c].M;
                double q  = (double)cases[c].Lambda;
                double r2 = rr * rr;
                double kexp = 48.0 * M * M / (r2 * r2 * r2)
                            - 96.0 * M * q * q / (r2 * r2 * r2 * rr)
                            + 56.0 * q * q * q * q / (r2 * r2 * r2 * r2);
                double krel = fabs(o[49] - kexp) / fabs(kexp);
                if (krel > maxRnK) maxRnK = krel;
            }

            if (cases[c].id == 3 || cases[c].id == 4) {
                // Contracted Bianchi identity: div_a G^{ab} = 0, i.e.
                //   div^b = g^{ma} g^{nb} (d_m G_{ab} - C^l_{ma} G_{lb}
                //                            - C^l_{mb} G_{al}).
                // G is emitted as lower indices; the connection comes from
                // differences of the emitted metric, and dG from differences of
                // the emitted Einstein tensor.  For a vacuum metric G itself is
                // roundoff small, so this is a consistency check on the emitted
                // tensor field rather than on the analytic solution.
                {
                    int ix[4];
                    ix[0] = (int)(p % (uint32_t)G[0]);
                    ix[1] = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                    ix[2] = (int)((p / ((uint32_t)G[0] * (uint32_t)G[1]))
                                  % (uint32_t)G[2]);
                    ix[3] = (int)(p / ((uint32_t)G[0] * (uint32_t)G[1]
                                       * (uint32_t)G[2]));
                    double gi[16];
                    if (invert4(g, gi)) {
                        double dg[4][16], dGm[4][16];
                        for (int mu = 0; mu < 4; ++mu)
                            for (int k = 0; k < 16; ++k) {
                                dg[mu][k]  = field_deriv(d, STRIDE, G, ix, mu,
                                                         k, (double)P.stepv[mu]);
                                dGm[mu][k] = field_deriv(d, STRIDE, G, ix, mu,
                                                         33 + k,
                                                         (double)P.stepv[mu]);
                            }
                        double Cr[4][16];
                        for (int k = 0; k < 4; ++k)
                        for (int i = 0; i < 4; ++i)
                        for (int j = 0; j < 4; ++j) {
                            double sum = 0.0;
                            for (int l = 0; l < 4; ++l)
                                sum += gi[4 * k + l]
                                     * (dg[i][4 * j + l] + dg[j][4 * i + l]
                                        - dg[l][4 * i + j]);
                            Cr[k][4 * i + j] = 0.5 * sum;
                        }
                        for (int nu = 0; nu < 4; ++nu) {
                            double dv = 0.0;
                            for (int mu = 0; mu < 4; ++mu)
                            for (int al = 0; al < 4; ++al) {
                                double q = 0.0;
                                for (int be = 0; be < 4; ++be) {
                                    double in = dGm[mu][4 * al + be];
                                    for (int l = 0; l < 4; ++l) {
                                        in -= Cr[l][4 * mu + al]
                                            * Gm[4 * l + be];
                                        in -= Cr[l][4 * mu + be]
                                            * Gm[4 * al + l];
                                    }
                                    q += gi[4 * nu + be] * in;
                                }
                                dv += gi[4 * mu + al] * q;
                            }
                            if (fabs(dv) > maxDivG) maxDivG = fabs(dv);
                        }
                    }
                }            }

            // FLRW: a(t) = 1 + H t + t^2 and spatial curvature k.  The closed
            // forms are ricciOf_flrw, scalarOf_flrw and einsteinOf_flrw; with
            // a'' = 2 the second-derivative term is exercised.
            if (cases[c].id == 5) {
                int i0 = (int)(p % (uint32_t)G[0]);
                int i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double t  = (double)P.lo[0] + (double)i0 * (double)P.stepv[0];
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double H  = (double)cases[c].M;
                double kk = (double)cases[c].Lambda;
                double a  = 1.0 + H * t + t * t;
                double ap = H + 2.0 * t;
                double app = 2.0;
                double s2 = g[15] / g[10];
                double c1 = a * app + 2.0 * ap * ap + 2.0 * kk;
                double expect[16] = {0};
                expect[0]  = -3.0 * app / a;
                expect[5]  = c1 / (1.0 - kk * rr * rr);
                expect[10] = c1 * rr * rr;
                expect[15] = c1 * rr * rr * s2;
                for (int i = 0; i < 16; ++i) {
                    double dev = fabs(ric[i] - expect[i]);
                    if (dev > maxFlrw) maxFlrw = dev;
                }
                double sexp = 6.0 * (app / a + (ap / a) * (ap / a)
                                     + kk / (a * a));
                double sdev = fabs(R - sexp);
                if (sdev > maxFlrw) maxFlrw = sdev;
                double gdev = fabs(Gm[0] - 3.0 * ((ap / a) * (ap / a)
                                                  + kk / (a * a)));
                if (gdev > maxFlrw) maxFlrw = gdev;

                // Extrinsic curvature of the curved slices.  With
                // h = diag(a^2/(1-k r^2), a^2 r^2, a^2 r^2 sin^2) the metric
                // gives K_ij = -1/2 d_t g_ij = -(a'/a) h_ij, hence
                // tr K = -3 a'/a and K.K = 3 (a'/a)^2, so the trace-square
                // combination is the kinetic value 6 (a'/a)^2.  The full
                // Hamiltonian constraint value adds 3R = 6k/a^2; the slice
                // carries no 3R of its own here, so the curvature term is
                // checked against the computed Einstein tensor through
                // 2 G_tt = 3R + (tr K)^2 - K.K.  The momentum constraint
                // vanishes because K^i_j = -(a'/a) delta^i_j is spatially
                // constant.
                {
                    double hd[3] = { a * a / (1.0 - kk * rr * rr),
                                     a * a * rr * rr,
                                     a * a * rr * rr * s2 };
                    double hi[3] = { 1.0 / hd[0], 1.0 / hd[1], 1.0 / hd[2] };
                    double trK = 0.0, ksq = 0.0;
                    for (int i = 0; i < 3; ++i) {
                        trK += hi[i] * o[70 + 3 * i + i];
                        for (int j = 0; j < 3; ++j) {
                            double kij = o[70 + 3 * i + j];
                            ksq += hi[i] * hi[j] * kij * kij;
                            double e = (i == j) ? -(ap / a) * hd[i] : 0.0;
                            double dev = fabs(kij - e);
                            if (dev > maxAdmCurved) maxAdmCurved = dev;
                        }
                    }
                    double dtr = fabs(trK + 3.0 * ap / a);
                    if (dtr > maxAdmCurved) maxAdmCurved = dtr;
                    double ham = trK * trK - ksq;
                    double dham = fabs(ham - 6.0 * (ap / a) * (ap / a));
                    if (dham > maxAdmCurved) maxAdmCurved = dham;
                    double hcons = fabs(2.0 * Gm[0] - (ham + 6.0 * kk / (a * a)));
                    if (hcons > maxAdmCurved) maxAdmCurved = hcons;
                }
            }

            // Anisotropic Bianchi I (Kasner) slicing: the exact vacuum solution has
            // K_ij = -(p_i/(1+t)) h_ij, trK = -1/(1+t), K.K = 1/(1+t)^2 and 3R = 0,
            // so the Hamiltonian value and 2G_tt vanish.
            if (cases[c].id == 9) {
                int i0 = (int)(p % (uint32_t)G[0]);
                double t  = (double)P.lo[0] + (double)i0 * (double)P.stepv[0];
                double sf = 1.0 + t;
                double pv[3] = { -1.0 / 3.0, 2.0 / 3.0, 2.0 / 3.0 };
                for (int i = 0; i < 16; ++i) {
                    double d1 = fabs(ric[i]);
                    if (d1 > maxKasner) maxKasner = d1;
                    double d2 = fabs(Gm[i]);
                    if (d2 > maxKasner) maxKasner = d2;
                }
                double hd[3] = { g[5], g[10], g[15] };
                double hi[3] = { 1.0 / hd[0], 1.0 / hd[1], 1.0 / hd[2] };
                double trK = 0.0, ksq = 0.0;
                for (int i = 0; i < 3; ++i) {
                    double kij = o[70 + 3 * i + i];
                    double e = -(pv[i] / sf) * hd[i];
                    if (fabs(kij - e) > maxKasner) maxKasner = fabs(kij - e);
                    trK += hi[i] * kij;
                    ksq += hi[i] * hi[i] * kij * kij;
                }
                if (fabs(trK + 1.0 / sf) > maxKasner) maxKasner = fabs(trK + 1.0 / sf);
                if (fabs(ksq - 1.0 / (sf * sf)) > maxKasner) maxKasner = fabs(ksq - 1.0 / (sf * sf));
                double ham = trK * trK - ksq;
                if (fabs(ham) > maxKasner) maxKasner = fabs(ham);
                if (fabs(2.0 * Gm[0]) > maxKasner) maxKasner = fabs(2.0 * Gm[0]);
                // Flow of the development: a central difference of the closed-form
                // metric must shear against twice the computed extrinsic curvature,
                // d_t h_ij = -2K_ij, and the mixed components must be parallel
                // transported, d_t K^i_j = (trK) K^i_j.
                const double dts = 1e-4;
                for (int i = 0; i < 3; ++i) {
                    double hp = pow(1.0 + t + dts, 2.0 * pv[i]);
                    double hm = pow(1.0 + t - dts, 2.0 * pv[i]);
                    double dh = (hp - hm) / (2.0 * dts);
                    double kij = o[70 + 3 * i + i];
                    double fdev = fabs(dh + 2.0 * kij);
                    if (fdev > maxKasnerFlow) maxKasnerFlow = fdev;
                    double dki = pv[i] / (sf * sf);
                    double fflow = fabs(dki - trK * hi[i] * kij);
                    if (fflow > maxKasnerFlow) maxKasnerFlow = fflow;
                }
            }

            // Conformally flat planar slice h_ij = (1 + r)^4 delta in static
            // coordinates.  The slice is at a moment of time symmetry, so the
            // Hamiltonian constraint is 3R = 2G_tt = 0, while the spatial
            // curvature is not flat: G must reproduce diag(0, 4, -2, -2)/(1+r)^2.
            if (cases[c].id == 10) {
                int i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double sw = 1.0 + rr;
                double s2 = sw * sw;
                double expect[16] = {0};
                expect[5]  = 4.0 / s2;
                expect[10] = -2.0 / s2;
                expect[15] = -2.0 / s2;
                for (int i = 0; i < 16; ++i) {
                    double dev = fabs(Gm[i] - expect[i]);
                    if (dev > maxPlanar) maxPlanar = dev;
                }
            }

            // Vacuum Milne slicing a(t) = 1 + t with k = -1: an exact curved
            // solution, so the Einstein tensor vanishes, and the ADM data
            // K_ij = -(a'/a) h_ij satisfy (trK)^2 - K.K = 3R + 6(a'/a)^2 with
            // 3R = 6k/a^2 = -6/a^2, i.e. the Hamiltonian value vanishes.
            if (cases[c].id == 8) {
                int i0 = (int)(p % (uint32_t)G[0]);
                int i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double t  = (double)P.lo[0] + (double)i0 * (double)P.stepv[0];
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double a  = 1.0 + t;
                double ap = 1.0;
                double s2 = g[15] / g[10];
                for (int i = 0; i < 16; ++i) {
                    double d1 = fabs(ric[i]);
                    if (d1 > maxMilne) maxMilne = d1;
                    double d2 = fabs(Gm[i]);
                    if (d2 > maxMilne) maxMilne = d2;
                }
                double kk = -1.0;
                double hd[3] = { a * a / (1.0 + rr * rr), a * a * rr * rr,
                                 a * a * rr * rr * s2 };
                double hi[3] = { 1.0 / hd[0], 1.0 / hd[1], 1.0 / hd[2] };
                double trK = 0.0, ksq = 0.0;
                for (int i = 0; i < 3; ++i) {
                    trK += hi[i] * o[70 + 3 * i + i];
                    for (int j = 0; j < 3; ++j) {
                        double kij = o[70 + 3 * i + j];
                        ksq += hi[i] * hi[j] * kij * kij;
                        double e = (i == j) ? -(ap / a) * hd[i] : 0.0;
                        double dev = fabs(kij - e);
                        if (dev > maxMilne) maxMilne = dev;
                    }
                }
                double dtr = fabs(trK + 3.0 * ap / a);
                if (dtr > maxMilne) maxMilne = dtr;
                double ham = trK * trK - ksq;
                double dkin = fabs(ham - 6.0 * (ap / a) * (ap / a));
                if (dkin > maxMilne) maxMilne = dkin;
                double hcons = fabs(2.0 * Gm[0] - (ham + 6.0 * kk / (a * a)));
                if (hcons > maxMilne) maxMilne = hcons;
            }

            // Flat FLRW in Cartesian coordinates: h_ij = a^2 delta_ij and the
            // extrinsic curvature read off from the metric is
            // K_ij = -1/2 d_t g_ij = -a a' delta_ij.  Check the tensor, its
            // trace -3 a'/a, its square 3 (a'/a)^2, and the ADM Hamiltonian
            // value (tr K)^2 - K_ij K^ij = 6 (a'/a)^2.  The momentum constraint
            // vanishes because K and h are spatially constant.
            if (cases[c].id == 7) {
                double H  = (double)cases[c].M;
                int i0 = (int)(p % (uint32_t)G[0]);
                double t  = (double)P.lo[0] + (double)i0 * (double)P.stepv[0];
                double a  = 1.0 + H * t + t * t;
                double ap = H + 2.0 * t;
                double a2 = a * a;
                double trK = (o[70] + o[74] + o[78]) / a2;
                double ksq = 0.0;
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j)
                        ksq += o[70 + 3 * i + j] * o[70 + 3 * i + j];
                ksq /= (a2 * a2);
                double ham = trK * trK - ksq;
                double hexp = 6.0 * (ap / a) * (ap / a);
                double dham = fabs(ham - hexp);
                if (dham > maxAdm) maxAdm = dham;
                double dtr = fabs(trK + 3.0 * ap / a);
                if (dtr > maxAdm) maxAdm = dtr;
                for (int i = 0; i < 3; ++i)
                    for (int j = 0; j < 3; ++j) {
                        double e = (i == j) ? -(a * ap) : 0.0;
                        double dev = fabs(o[70 + 3 * i + j] - e);
                        if (dev > maxAdm) maxAdm = dev;
                    }
            }

            // Interior Schwarzschild (incompressible sphere): constant density
            // rho = 3/(8 pi Rc^2) and pressure
            // p = rho (2 cos chi_a / (3 cos chi_a - cos chi) - 1), with
            // cos chi = sqrt(1 - r^2/Rc^2).  Checks the Einstein tensor of the
            // interior metric against the closed form. Neither the field
            // equations nor the junction to the exterior is formalised; this
            // row checks a classical formula only.
            if (cases[c].id == 6) {
                int i1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                double rr = (double)P.lo[1] + (double)i1 * (double)P.stepv[1];
                double Rc = (double)cases[c].M;
                double Ra = (double)cases[c].Lambda;
                double c  = sqrt(1.0 - Ra * Ra / (Rc * Rc));
                double u  = 1.0 - rr * rr / (Rc * Rc);
                double cc = sqrt(u);
                double A  = 1.5 * c - 0.5 * cc;
                double rho = 3.0 / (8.0 * PI * Rc * Rc);
                double pr  = rho * (2.0 * c / (3.0 * c - cc) - 1.0);
                double s2  = g[15] / g[10];
                double expect[16] = {0};
                expect[0]  = 3.0 * (A * A) / (Rc * Rc);
                expect[5]  = (8.0 * PI * pr) / u;
                expect[10] = 8.0 * PI * pr * rr * rr;
                expect[15] = 8.0 * PI * pr * rr * rr * s2;
                for (int i = 0; i < 16; ++i) {
                    double dev = fabs(Gm[i] - expect[i]);
                    if (dev > maxInterior) maxInterior = dev;
                }
            }

            // The Gauss-Codazzi decomposition proved in
            // Gravitation.AdaptedSlicing, for the synchronous cases (unit lapse,
            // vanishing shift).  The connection, the four-dimensional Riemann
            // tensor and the extrinsic curvature are rebuilt from an analytic
            // copy of the metric with the shader's 1e-4 central differences, so
            // the residuals are at roundoff; the Ricci components on the left of
            // the last three identities are the emitted ones, so those compare
            // the shader against the decomposition.
            if (cases[c].id == 5 || cases[c].id == 7 || cases[c].id == 8 ||
                cases[c].id == 9 || cases[c].id == 10) {
                int j0 = (int)(p % (uint32_t)G[0]);
                int j1 = (int)((p / (uint32_t)G[0]) % (uint32_t)G[1]);
                int j2 = (int)((p / ((uint32_t)G[0] * (uint32_t)G[1]))
                               % (uint32_t)G[2]);
                int j3 = (int)(p / ((uint32_t)G[0] * (uint32_t)G[1]
                                    * (uint32_t)G[2]));
                double xh[4];
                xh[0] = (double)P.lo[0] + j0 * (double)P.stepv[0];
                xh[1] = (double)P.lo[1] + j1 * (double)P.stepv[1];
                xh[2] = (double)P.lo[2] + j2 * (double)P.stepv[2];
                xh[3] = (double)P.lo[3] + j3 * (double)P.stepv[3];
                double mh = (double)cases[c].M, lh = (double)cases[c].Lambda;
                double gh0[16], ghi[16], dgh[4][16], Ch[64], dCh[4][64];
                if (metric_host(cases[c].id, mh, lh, xh, gh0)
                    && invert4(gh0, ghi)) {
                    dmetric_host(cases[c].id, mh, lh, xh, gh, dgh);
                    christoffel_from(gh0, dgh, Ch);
                    int okh = 1;
                    for (int mu = 0; mu < 4 && okh; ++mu) {
                        double xp[4] = {xh[0], xh[1], xh[2], xh[3]};
                        double xm[4] = {xh[0], xh[1], xh[2], xh[3]};
                        xp[mu] += gh;
                        xm[mu] -= gh;
                        double Cp[64], Cm[64];
                        okh = christoffel_host(cases[c].id, mh, lh, xp, gh, Cp)
                           && christoffel_host(cases[c].id, mh, lh, xm, gh, Cm);
                        for (int k = 0; k < 64; ++k)
                            dCh[mu][k] = (Cp[k] - Cm[k]) / (2.0 * gh);
                    }
                    if (okh) {
                        double adev = fabs(gh0[0] + 1.0);
                        for (int i = 1; i < 4; ++i)
                            adev = fmax(adev, fabs(gh0[i]));
                        if (adev > maxAdapted) maxAdapted = adev;

                        double hiS[3][3], Kij[3][3], Kmx[3][3];
                        for (int i = 0; i < 3; ++i)
                            for (int j = 0; j < 3; ++j) {
                                hiS[i][j] = ghi[4 * (i + 1) + (j + 1)];
                                Kij[i][j] = -0.5 * dgh[0][4 * (i + 1) + (j + 1)];
                            }
                        for (int i = 0; i < 3; ++i)
                            for (int j = 0; j < 3; ++j) {
                                double sum = 0.0;
                                for (int m = 0; m < 3; ++m)
                                    sum += hiS[i][m] * Kij[m][j];
                                Kmx[i][j] = sum;
                            }
                        double trK = 0.0;
                        for (int i = 0; i < 3; ++i) trK += Kmx[i][i];
                        double KK = 0.0;
                        for (int a = 0; a < 3; ++a)
                            for (int b = 0; b < 3; ++b)
                                KK += Kmx[a][b] * Kmx[b][a];

                        double R4h[4][4][4][4];
                        for (int rho = 0; rho < 4; ++rho)
                        for (int sig = 0; sig < 4; ++sig)
                        for (int mu = 0; mu < 4; ++mu)
                        for (int nu = 0; nu < 4; ++nu) {
                            double sum = ch(dCh[mu], rho, nu, sig)
                                       - ch(dCh[nu], rho, mu, sig);
                            for (int l = 0; l < 4; ++l)
                                sum += ch(Ch, rho, mu, l) * ch(Ch, l, nu, sig)
                                     - ch(Ch, rho, nu, l) * ch(Ch, l, mu, sig);
                            R4h[rho][sig][mu][nu] = sum;
                        }
                        double R3h[3][3][3][3];
                        for (int a = 0; a < 3; ++a)
                        for (int b = 0; b < 3; ++b)
                        for (int cc2 = 0; cc2 < 3; ++cc2)
                        for (int dd = 0; dd < 3; ++dd) {
                            double sum = ch(dCh[cc2 + 1], a + 1, dd + 1, b + 1)
                                       - ch(dCh[dd + 1], a + 1, cc2 + 1, b + 1);
                            for (int e = 0; e < 3; ++e)
                                sum += ch(Ch, a + 1, cc2 + 1, e + 1)
                                         * ch(Ch, e + 1, dd + 1, b + 1)
                                     - ch(Ch, a + 1, dd + 1, e + 1)
                                         * ch(Ch, e + 1, cc2 + 1, b + 1);
                            R3h[a][b][cc2][dd] = sum;
                        }

                        // Gauss: R^a_{bcd} = 3R^a_{bcd} + K^a_c K_bd - K^a_d K_bc
                        for (int a = 0; a < 3; ++a)
                        for (int b = 0; b < 3; ++b)
                        for (int cc2 = 0; cc2 < 3; ++cc2)
                        for (int dd = 0; dd < 3; ++dd) {
                            double lhs = 0.0;
                            for (int m = 0; m < 4; ++m)
                                for (int n = 0; n < 4; ++n)
                                    lhs += ghi[4 * (a + 1) + m] * gh0[4 * m + n]
                                         * R4h[n][b + 1][cc2 + 1][dd + 1];
                            double rhs = R3h[a][b][cc2][dd]
                                       + Kmx[a][cc2] * Kij[b][dd]
                                       - Kmx[a][dd] * Kij[b][cc2];
                            double sc = fabs(lhs) + fabs(R3h[a][b][cc2][dd])
                                      + fabs(Kmx[a][cc2] * Kij[b][dd])
                                      + fabs(Kmx[a][dd] * Kij[b][cc2]);
                            double dev = fabs(lhs - rhs) / (1.0 + sc);
                            if (dev > maxGauss) maxGauss = dev;
                        }

                        // Codazzi-Mainardi: R^t_ijk = -(D_j K_ik - D_k K_ij)
                        for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j)
                        for (int k = 0; k < 3; ++k) {
                            double lhs = R4h[0][i + 1][j + 1][k + 1];
                            double djKik = -ch(dCh[j + 1], 0, i + 1, k + 1);
                            double dkKij = -ch(dCh[k + 1], 0, i + 1, j + 1);
                            double cj = 0.0, ck = 0.0;
                            for (int m = 0; m < 3; ++m) {
                                cj += ch(Ch, m + 1, j + 1, i + 1) * Kij[m][k]
                                    + ch(Ch, m + 1, j + 1, k + 1) * Kij[i][m];
                                ck += ch(Ch, m + 1, k + 1, i + 1) * Kij[m][j]
                                    + ch(Ch, m + 1, k + 1, j + 1) * Kij[i][m];
                            }
                            double rhs = -((djKik - cj) - (dkKij - ck));
                            double sc = fabs(lhs) + fabs(djKik) + fabs(cj)
                                      + fabs(dkKij) + fabs(ck);
                            double dev = fabs(lhs - rhs) / (1.0 + sc);
                            if (dev > maxCodazzi) maxCodazzi = dev;
                        }

                        // Spatial block: R_ij = 3R_ij - d_t K_ij + (trK) K_ij
                        //                        - 2 K_im K^m_j
                        for (int i = 0; i < 3; ++i)
                        for (int j = 0; j < 3; ++j) {
                            double lhs = ric[4 * (i + 1) + (j + 1)];
                            double R3ij = 0.0;
                            for (int a = 0; a < 3; ++a) R3ij += R3h[a][i][a][j];
                            double dtKij = -ch(dCh[0], 0, i + 1, j + 1);
                            double rhs = R3ij - dtKij + trK * Kij[i][j];
                            double sc = fabs(lhs) + fabs(R3ij) + fabs(dtKij)
                                      + fabs(trK * Kij[i][j]);
                            for (int m = 0; m < 3; ++m) {
                                rhs -= 2.0 * Kij[i][m] * Kmx[m][j];
                                sc += 2.0 * fabs(Kij[i][m] * Kmx[m][j]);
                            }
                            double dev = fabs(lhs - rhs) / (1.0 + sc);
                            if (dev > maxSpBlock) maxSpBlock = dev;
                        }

                        // Mixed: R_ti = d_i (trK) - D_j K^j_i, the gradient of
                        // the trace taken termwise as in the Lean statement.
                        for (int i = 0; i < 3; ++i) {
                            double diK = 0.0;
                            for (int j = 0; j < 3; ++j)
                                for (int m = 0; m < 3; ++m) {
                                    double dhinv = 0.0;
                                    for (int a = 0; a < 3; ++a)
                                        for (int b = 0; b < 3; ++b)
                                            dhinv -= hiS[j][a] * hiS[m][b]
                                                   * dgh[i + 1][4 * (a + 1)
                                                                + (b + 1)];
                                    diK += dhinv * Kij[m][j]
                                         + hiS[j][m]
                                           * (-ch(dCh[i + 1], 0, m + 1, j + 1));
                                }
                            double div = 0.0;
                            for (int j = 0; j < 3; ++j)
                                for (int m = 0; m < 3; ++m) {
                                    double dhinv = 0.0;
                                    for (int a = 0; a < 3; ++a)
                                        for (int b = 0; b < 3; ++b)
                                            dhinv -= hiS[j][a] * hiS[m][b]
                                                   * dgh[j + 1][4 * (a + 1)
                                                                + (b + 1)];
                                    div += dhinv * Kij[m][i]
                                         + hiS[j][m]
                                           * (-ch(dCh[j + 1], 0, m + 1, i + 1))
                                         + ch(Ch, j + 1, j + 1, m + 1) * Kmx[m][i]
                                         - ch(Ch, m + 1, j + 1, i + 1) * Kmx[j][m];
                                }
                            double dev = fabs(ric[4 * 0 + (i + 1)] - (diK - div))
                                       / (1.0 + fabs(diK) + fabs(div));
                            if (dev > maxMixed) maxMixed = dev;
                        }

                        // Time-time: R_tt = d_t (trK) - K^a_b K^b_a
                        double TD = 0.0;
                        {
                            for (int j = 0; j < 3; ++j)
                                for (int m = 0; m < 3; ++m) {
                                    double dhinv = 0.0;
                                    for (int a = 0; a < 3; ++a)
                                        for (int b = 0; b < 3; ++b)
                                            dhinv -= hiS[j][a] * hiS[m][b]
                                                   * dgh[0][4 * (a + 1) + (b + 1)];
                                    TD += dhinv * Kij[m][j]
                                         + hiS[j][m]
                                           * (-ch(dCh[0], 0, m + 1, j + 1));
                                }
                            double dev = fabs(ric[0] - (TD - KK))
                                       / (1.0 + fabs(TD) + fabs(KK));
                            if (dev > maxTT) maxTT = dev;
                        }

                        // Scalar: R = 3R + (trK)^2 - K_ab K^ba - d_t(trK)
                        //                    - h^{ij} d_t K_ij, the two trace
                        // derivatives taken termwise as in the Lean statement.
                        {
                            double R3s = 0.0, R4s = -ric[0], DD = 0.0;
                            for (int i = 0; i < 3; ++i)
                            for (int j = 0; j < 3; ++j) {
                                double R3ij = 0.0;
                                for (int a = 0; a < 3; ++a) R3ij += R3h[a][i][a][j];
                                R3s += hiS[i][j] * R3ij;
                                R4s += hiS[i][j] * ric[4 * (i + 1) + (j + 1)];
                                DD += hiS[i][j] * (-ch(dCh[0], 0, i + 1, j + 1));
                            }
                            double rhs = R3s + trK * trK - KK - TD - DD;
                            double dev = fabs(R4s - rhs)
                                       / (1.0 + fabs(R4s) + fabs(R3s) + trK * trK
                                          + fabs(KK) + fabs(TD) + fabs(DD));
                            if (dev > maxScalar) maxScalar = dev;
                        }
                    }
                }
            }
        }
        vkUnmapMemory(gDev, gMem);

        int bad = 0;
        if (cases[c].id <= 2 && maxDev > cases[c].tol) bad = 1;
        if ((cases[c].id == 1 || cases[c].id == 2) &&
            (maxEdev > eTol || maxRtr > eTol || maxRtt > eTol ||
             maxRrr > eTol || maxRtp > eTol))
            bad = 1;
        if (cases[c].id == 1 && maxKrel > kTol) bad = 1;
        if (cases[c].id == 2 && maxKsds > kTol) bad = 1;
        if (cases[c].id == 3 &&
            (maxRic > cases[c].tol || maxG > cases[c].tol ||
             maxKerrK > cases[c].tol || maxDivG > divTol))
            bad = 1;
        if (cases[c].id == 4 &&
            (maxMaxwell > cases[c].tol || maxRnK > cases[c].tol ||
             maxR > cases[c].tol || maxDivG > divRnTol))
            bad = 1;
        if (cases[c].id == 5 && maxFlrw > cases[c].tol) bad = 1;
        if (cases[c].id == 5 && maxAdmCurved > cases[c].tol) bad = 1;
        if (cases[c].id == 7 && maxAdm > cases[c].tol) bad = 1;
        if (cases[c].id == 8 && maxMilne > cases[c].tol) bad = 1;
        if (cases[c].id == 9 && maxKasner > cases[c].tol) bad = 1;
        if (cases[c].id == 9 && maxKasnerFlow > cases[c].tol) bad = 1;
        if (cases[c].id == 10 && maxPlanar > cases[c].tol) bad = 1;
        if (cases[c].id == 6 && maxInterior > cases[c].tol) bad = 1;
        if ((cases[c].id == 5 || cases[c].id == 7 || cases[c].id == 8 ||
             cases[c].id == 9 || cases[c].id == 10) &&
            (maxAdapted > 1e-6 || maxGauss > gcTol || maxCodazzi > gcTol ||
             maxSpBlock > gcTol || maxMixed > gcTol || maxTT > gcTol ||
             maxScalar > gcTol))
            bad = 1;
        if (cases[c].id <= 2 && maxRicFrame > eTol) bad = 1;
        if (cases[c].id != 3 && maxBdev > eTol) bad = 1;
        if (cases[c].id == 4 && maxRnFrame > eTol) bad = 1;
        if (cases[c].id == 3 && (maxKerrW > 1e-5 || maxKerrOrtho > eTol)) bad = 1;
        if (cases[c].id == 3 && maxKerrP2 > 1e-5) bad = 1;
        if (cases[c].id == 3 && maxKerrB < 1e-3) bad = 1;
        if (cases[c].id == 5 || cases[c].id == 7 || cases[c].id == 8 ||
            cases[c].id == 9 || cases[c].id == 10)
            printf("        Gauss-Codazzi |Gauss| = %.2e, |Codazzi| = %.2e, |R_ij| = %.2e, |R_ti| = %.2e, |R_tt| = %.2e, |R| = %.2e  (tol %.0e)  [%s]\n",
                   maxGauss, maxCodazzi, maxSpBlock, maxMixed, maxTT, maxScalar, gcTol,
                   (maxAdapted <= 1e-6 && maxGauss <= gcTol
                    && maxCodazzi <= gcTol && maxSpBlock <= gcTol
                    && maxMixed <= gcTol && maxTT <= gcTol
                    && maxScalar <= gcTol) ? "ok" : "FAIL");
        if (bad) failures++;
        const char *verdict = bad ? "FAIL" : "ok";

        printf("case %d  %-32s\n", cases[c].id, cases[c].name);
        printf("        max|Ric| = %.3e   max|R| = %.3e   max|G| = %.3e\n",
               maxRic, maxR, maxG);
        if (cases[c].id == 2)
            printf("        max|Ric - Lambda g| = %.3e  (tol %.0e)  [%s]\n",
                   maxDev, cases[c].tol, verdict);
        else if (cases[c].id == 3)
            printf("        vacuum  max|Ric|, max|G| = %.3e  (tol %.0e)  [%s]\n",
                   fmax(maxRic, maxG), cases[c].tol, verdict);
        else if (cases[c].id == 4)
            printf("        max|G - 8 pi T_Maxwell| = %.3e  (tol %.0e)  [%s]\n",
                   maxMaxwell, cases[c].tol, verdict);
        else if (cases[c].id == 5) {
            printf("        max|Ric, R, G - FLRW closed form| = %.3e  (tol %.0e)  [%s]\n",
                   maxFlrw, cases[c].tol, maxFlrw <= cases[c].tol ? "ok" : "FAIL");
            printf("        ADM |K + a'/a h|, |trK + 3a'/a|, |(trK)^2 - K.K - 6H^2|, |2G_tt - 3R - (trK)^2 + K.K| = %.3e  (tol %.0e)  [%s]\n",
                   maxAdmCurved, cases[c].tol,
                   maxAdmCurved <= cases[c].tol ? "ok" : "FAIL");
        }
        else if (cases[c].id == 9) {
            printf("        vacuum |Ric|, |G|, and ADM |K + p/(1+t) h|, |trK + 1/(1+t)|, |K.K - 1/(1+t)^2|, |2G_tt| = %.3e  (tol %.0e)  [%s]\n",
                   maxKasner, cases[c].tol, maxKasner <= cases[c].tol ? "ok" : "FAIL");
            printf("        ADM flow |d_t h + 2K|, |d_t K^i_j - (trK) K^i_j| = %.3e  (tol %.0e)  [%s]\n",
                   maxKasnerFlow, cases[c].tol,
                   maxKasnerFlow <= cases[c].tol ? "ok" : "FAIL");
        }
        else if (cases[c].id == 10)
            printf("        time symmetric |2G_tt - 3R| and |G - diag(0,4,-2,-2)/(1+r)^2| = %.3e  (tol %.0e)  [%s]\n",
                   maxPlanar, cases[c].tol, maxPlanar <= cases[c].tol ? "ok" : "FAIL");
        else if (cases[c].id == 8)
            printf("        vacuum |Ric|, |G|, and ADM |K + a'/a h|, |trK + 3a'/a|, |2G_tt - 3R - (trK)^2 + K.K| = %.3e  (tol %.0e)  [%s]\n",
                   maxMilne, cases[c].tol, maxMilne <= cases[c].tol ? "ok" : "FAIL");
        else if (cases[c].id == 7)
            printf("        ADM |K + a a' delta|, |trK + 3H|, |(trK)^2 - K.K - 6H^2| = %.3e  (tol %.0e)  [%s]\n",
                   maxAdm, cases[c].tol, maxAdm <= cases[c].tol ? "ok" : "FAIL");
        else if (cases[c].id == 6)
            printf("        max|G - 8 pi diag(rho, p, p, p)| = %.3e  (tol %.0e)  [%s]\n",
                   maxInterior, cases[c].tol, verdict);
        else
            printf("        max|Ric| = %.3e  (tol %.0e)  [%s]\n", maxDev,
                   cases[c].tol, verdict);
        if (cases[c].id <= 2)
            printf("        frame Ricci |Ric - Lambda eta| = %.3e  (tol %.0e)  [%s]\n",
                   maxRicFrame, eTol, maxRicFrame <= eTol ? "ok" : "FAIL");
        if (cases[c].id == 1 || cases[c].id == 2) {
            if (cases[c].id == 1)
                printf("        Kretschmann |K - 48M^2/r^6| / (48M^2/r^6) = %.3e  (tol %.0e)  [%s]\n",
                       maxKrel, kTol, maxKrel <= kTol ? "ok" : "FAIL");
            if (cases[c].id == 2)
                printf("        Kretschmann |K - 48M^2/r^6 - 8L^2/3| / (48M^2/r^6 + 8L^2/3) = %.3e  (tol %.0e)  [%s]\n",
                       maxKsds, kTol, maxKsds <= kTol ? "ok" : "FAIL");
            printf("        Weyl electric part |E - diag(0,-2k,k,k)| = %.3e  (tol %.0e)  [%s]\n",
                   maxEdev, eTol, maxEdev <= eTol ? "ok" : "FAIL");
            printf("        R^t_rtr          |R - (2M/r^3 + L/3)/f| = %.3e  (tol %.0e)  [%s]\n",
                   maxRtr, eTol, maxRtr <= eTol ? "ok" : "FAIL");
            printf("        R^t_thetatheta   |R - (L r^2/3 - M/r)| = %.3e  (tol %.0e)  [%s]\n",
                   maxRtt, eTol, maxRtt <= eTol ? "ok" : "FAIL");
            printf("        R^r_thetar       |R - (L r^2/3 - M/r)| = %.3e  (tol %.0e)  [%s]\n",
                   maxRrr, eTol, maxRrr <= eTol ? "ok" : "FAIL");
            printf("        R^theta_phitheta |R - (2M/r + L r^2/3) sin^2| = %.3e  (tol %.0e)  [%s]\n",
                   maxRtp, eTol, maxRtp <= eTol ? "ok" : "FAIL");
        }
        if (cases[c].id == 3) {
            printf("        Kretschmann |K - 48M^2(..)/Sigma^6| rel = %.3e  (tol %.0e)  [%s]\n",
                   maxKerrK, cases[c].tol, maxKerrK <= cases[c].tol ? "ok" : "FAIL");
            printf("        contracted Bianchi |div_a G^{ab}| = %.3e  (tol %.0e)  [%s]\n",
                   maxDivG, divTol, maxDivG <= divTol ? "ok" : "FAIL");
            printf("        frame orthonormality defect = %.3e  (tol %.0e)  [%s]\n",
                   maxKerrOrtho, eTol, maxKerrOrtho <= eTol ? "ok" : "FAIL");
            printf("        type-D |E.E - B.B - K/8| = %.3e  (tol 1e-05)  [%s]\n",
                   maxKerrW, maxKerrW <= 1e-5 ? "ok" : "FAIL");
            printf("        rotating magnetic part max|B_ab| = %.3e  (must exceed 1e-03)  [%s]\n",
                   maxKerrB, maxKerrB >= 1e-3 ? "ok" : "FAIL");
            printf("        frame Weyl vs Psi_2 = -M/(r - i a cos theta)^3: |E - diag(0,2Re,-Re,-Re)|, |B - diag(0,-2Im,Im,Im)| = %.3e  (tol 1e-05)  [%s]\n",
                   maxKerrP2, maxKerrP2 <= 1e-5 ? "ok" : "FAIL");
        }
        if (cases[c].id == 4) {
            printf("        Kretschmann |K - 48M^2/r^6 + 96MQ^2/r^7 - 56Q^4/r^8| rel = %.3e  (tol %.0e)  [%s]\n",
                   maxRnK, cases[c].tol, maxRnK <= cases[c].tol ? "ok" : "FAIL");
            printf("        max|R| = %.3e  (traceless Maxwell source, tol %.0e)  [%s]\n",
                   maxR, cases[c].tol, maxR <= cases[c].tol ? "ok" : "FAIL");
            printf("        contracted Bianchi |div_a G^{ab}| = %.3e  (tol %.0e)  [%s]\n",
                   maxDivG, divRnTol, maxDivG <= divRnTol ? "ok" : "FAIL");
        }
        if (cases[c].id != 3)
            printf("        Weyl magnetic part |B_ab| = %.3e  (tol %.0e)  [%s]\n",
                   maxBdev, eTol, maxBdev <= eTol ? "ok" : "FAIL");
        if (cases[c].id == 4)
            printf("        frame Ricci |Ric - diag(Q^2/r^4, -Q^2/r^4, Q^2/r^4, Q^2/r^4)| = %.3e  (tol %.0e)  [%s]\n",
                   maxRnFrame, eTol, maxRnFrame <= eTol ? "ok" : "FAIL");
        printf("\n");
    }

    vkDeviceWaitIdle(gDev);
    vkDestroyPipeline(gDev, gPipe, NULL);
    vkDestroyPipelineLayout(gDev, gPl, NULL);
    vkDestroyDescriptorPool(gDev, gDpool, NULL);
    vkDestroyDescriptorSetLayout(gDev, gDsl, NULL);
    vkFreeMemory(gDev, gMem, NULL);
    vkDestroyBuffer(gDev, gBuf, NULL);
    vkDestroyCommandPool(gDev, gPool, NULL);
    vkDestroyDevice(gDev, NULL);
    vkDestroyInstance(gInstance, NULL);

    printf("%s\n", failures == 0 ? "all cases within tolerance"
                                 : "some cases exceeded tolerance");
    return failures == 0 ? 0 : 1;
}
