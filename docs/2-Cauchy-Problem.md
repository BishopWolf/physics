# The Initial-Value Problem for the Einstein Equations

*Constraints, a linear Cauchy theorem, and the developments that exist*

**Alex Vergara Gil**

3 December 2026

> **Second of four accounts.** This account has one goal: to determine what
> initial data must satisfy, what a Cauchy theorem has to supply, and exactly
> which developments are constructed. It does not claim the general existence
> theorem. The first account proves that explicit metrics solve their field
> equations; the third states the Choquet–Bruhat–Geroch theorem and measures
> the distance to it; the fourth treats the modified theories.

---

## Abstract

The initial-value formulation of general relativity rests on two independent
layers: the constraint equations on a Cauchy slice, and local well-posedness of
the evolution equations. This account reports the first layer as established in
a machine-checked development—the Hamiltonian and momentum constraints, their
moment-of-time-symmetry and maximal-slicing reductions, flat vacuum data, and
non-vacuum and inhomogeneous data sets showing that the constraints are not
automatic—together with local existence and uniqueness for the geodesic Cauchy
problem via Picard–Lindelöf.

It then establishes a genuine PDE Cauchy theorem: the d'Alembert formula solves
the one-dimensional wave equation with prescribed initial position and velocity,
including the proof that $\partial_t^2u=\partial_x^2u$. The energy method gives
zero-data uniqueness on a closed interval and, applied to the difference of two
solutions, general-data uniqueness under explicit regularity and boundary
hypotheses; a three-dimensional box version is also established. This is a
linear model, not the Einstein equations.

Beyond the linear model, the reduced Einstein equations are solved for the
isotropic family at every spatial curvature, flat, curved and vacuum: any
initial scale factor and expansion rate satisfying the Hamiltonian constraint
give a development on a neighbourhood of the slice, with the wave gauge and all
four field equations recovered and with uniqueness in the same gauge. The
anisotropic Bianchi I data extend this to a development that is not isotropic,
and the conformally flat planar slice supplies the first inhomogeneous
constraint data of the series. These are symmetric or time-symmetric families,
not the general theorem, but each is a complete instance of the chain from data
to development.

The account closes by naming what the initial-value problem still lacks—a
general solution of the constraints and a quasilinear existence theorem for
non-symmetric data—and leaves the layered decomposition of that gap to the
third account.

**Keywords:** general relativity · Cauchy problem · ADM constraints ·
wave equation · energy method · formal verification

---

## 1. The goal

The first account answers questions of the form: *given this metric, what is
its curvature, and does it solve this field equation?* That is solution theory.
It is not existence theory. The statement that *arbitrary* constraint-satisfying
initial data have a development is a theorem of quasilinear hyperbolic PDE
theory, not a corollary of any curvature computation.

This account isolates the initial-value problem, and it has a single goal: to
say exactly what is established about it here. That decomposes into three
questions, in the order a physicist meets them.

1. What must initial data satisfy? The constraint equations are recorded,
   reduced in the standard ways, and exercised on data that are not flat, not
   vacuum, not isotropic and not homogeneous.
2. What does a Cauchy theorem have to supply? The answer is modelled first by
   the geodesic problem, where Picard–Lindelöf applies, and then by the wave
   equation, where an energy argument supplies uniqueness.
3. Which developments are actually constructed? The isotropic family at
   arbitrary spatial curvature, its vacuum member, the anisotropic Bianchi I
   family and the time-symmetric inhomogeneous slice.

The division from the first account is also honest about dependencies. The
constraint layer is pointwise: it checks the constraint *expressions* once the
metric, its spatial curvature and the derivative of the extrinsic curvature are
supplied. It does not solve the constraints in general. The geodesic layer
proves local existence on a coordinate domain. Neither is a substitute for the
quasilinear PDE theorem, and this account never presents them as one.

## 2. Initial data and the constraint equations

In the ADM 3+1 decomposition, a spacetime is foliated by spacelike slices
$\Sigma_t$. On a slice $\Sigma$, the initial data consist of a Riemannian
3-metric $h_{ij}$, a symmetric extrinsic curvature $K_{ij}$, and the
3-dimensional scalar curvature ${}^{3}R$ determined by $h$. The vacuum
constraints are

$$
H={}^{3}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}=0,
\qquad
M_i=\nabla_j K^i{}_j-\nabla_i\operatorname{tr}K=0.
$$

The Hamiltonian constraint fixes the scalar curvature of the slice in terms of
the extrinsic curvature; the momentum constraint fixes the divergence of
$K$. They are four equations for the twelve components of $(h,K)$, so the
initial data are not arbitrary: four degrees of freedom are constrained, and
the remaining freedom is the physical gravitational data.

The simplest reduction is a moment of time symmetry, $K=0$, where
$H={}^{3}R$. A scalar-flat slice is therefore vacuum data. Under maximal
slicing, $\operatorname{tr}K=0$, the Hamiltonian constraint becomes
${}^{3}R=K_{ij}K^{ij}$. Constant extrinsic curvature satisfies the momentum
constraint, but not every constant $K$ satisfies the Hamiltonian constraint:
flat space with $K=0$ is vacuum, while flat space with
$K=\mathrm{diag}(1,1,0)$ has $H=2$. The constraints are therefore not
automatic, and the non-vacuum example is included precisely to make that point.

For a flat expanding family of slices, $a(t)=1+Ht+t^2$, the slices carry
${}^{3}R=0$ and $K_{ij}=-aa'\delta_{ij}$, so $\operatorname{tr}K=-3a'/a$ and
the Hamiltonian value is purely kinetic, $(\operatorname{tr}K)^2-K_{ij}K^{ij}
=6(a'/a)^2$; the momentum constraint vanishes because the data are spatially
constant. An independent numerical evaluation of the extrinsic curvature of
these slices recovers the extrinsic curvature, its trace and the Hamiltonian
value to $1.3\times10^{-7}$, the level of discretisation noise, so the
constraint data used in the development are not merely assumed consistent but
checked against the closed forms.

The flat case is not special. For a spatially curved slicing the spatial metric
is $h_{ij}=(a\psi)^2\delta_{ij}$ in isotropic coordinates, and the extrinsic
curvature read off from the metric is still $K_{ij}=-(a'/a)h_{ij}$. In mixed
form $K^i{}_j=-(a'/a)\delta^i{}_j$ is spatially constant, so the momentum
constraint vanishes identically for every conformal factor, and the kinetic
combination $(\operatorname{tr}K)^2-K_{ij}K^{ij}$ is still $6(a'/a)^2$. The
spatial curvature enters only through ${}^{3}R$: the Hamiltonian constraint
value of such data is ${}^{3}R+6(a'/a)^2$, and for curvature $k$ the closed form
is $6(a'/a)^2+6k/a^2$. The curvature term itself is not assumed: differentiating
the Christoffel symbols of $(a\psi)^2\delta_{ij}$ gives a Ricci tensor equal to
$(2k/s^2)\delta_{ij}$ with $s=1+k|x|^2/4$, hence ${}^{3}R=6k/a^2$ on the slice.
With the data condition $3((a')^2+k)=\Lambda a^2$ the Hamiltonian constraint
therefore takes the value $2\Lambda$, which is exactly the condition used to
set up the development. The numerical pass confirms the extrinsic curvature,
its trace, the kinetic combination and the curvature term on the curved slicing
$k=0.3$ to $9.4\times10^{-7}$, tying the curvature term to the computed
Einstein tensor through $2G_{tt}={}^{3}R+(\operatorname{tr}K)^2-K_{ij}K^{ij}$.
So both constraints are controlled for curved expanding data as well, not only
for the flat family.

The development checks these equations once $h$, $K$, ${}^{3}R$ and the
derivative of $K$ are supplied. A coordinate layer computes the spatial Riemann
tensor from a metric field and the derivative of $K$ from the extrinsic
curvature field, and rebuilds the Minkowski data end to end. A nonconstant
warped metric,
$$
h=dx_0^2+(1+x_0^2)\left(dx_1^2+dx_2^2\right),
$$
gives $R_{0101}=-1$, so the derived curvature is not merely the flat
constant case. At the field level, the construction leaves the metric
regularity, Christoffel and vacuum-constraint hypotheses explicit. The result
is a global coordinate wrapping with isometric transition compatibility, not
arbitrary multi-chart gluing.

Two restrictions matter for what follows. First, ${}^{3}R$ remains an input to
the constraint check: the development verifies the constraint equation rather
than constructing ${}^{3}R$ intrinsically on a manifold. Second, $h$ and $K$
are matrix fields in a coordinate system, not geometric tensors on an arbitrary
3-manifold. The development therefore establishes the *algebra* of the
constraints, which is exactly what a pointwise account can do, and stops short
of the geometric data a Cauchy theorem needs.

## 3. The geodesic Cauchy problem

A geodesic $x^\mu(\lambda)$ obeys

$$
\frac{d^2x^\mu}{d\lambda^2}
+\Gamma^\mu{}_{\rho\sigma}
\frac{dx^\rho}{d\lambda}
\frac{dx^\sigma}{d\lambda}=0.
$$

Writing $z=(x,\dot x)$, this becomes the first-order autonomous system

$$
\dot z=F(z),
\qquad
F(x,v)=\left(v,-\Gamma(x)(v,v)\right).
$$

For $C^1$ Christoffel symbols, Picard–Lindelöf gives a solution on some
interval $(-\varepsilon,\varepsilon)$ for every initial position and
velocity, and uniqueness on any interval where $F$ is Lipschitz. In flat
space the solution is the straight line
$x^\mu(\lambda)=x^\mu_0+\lambda v^\mu_0$.

This is local existence for test particles. It is stated for a Christoffel
field on a coordinate domain, not for a connection on a manifold, and it proves
no global continuation or maximal-interval theorem. It is the natural ODE
shadow of the initial-value problem, not the field-equation Cauchy problem.

## 4. A PDE Cauchy theorem: the wave equation

The constraint and geodesic layers are not yet a PDE existence theorem for the
field equations. The first PDE layer is the one-dimensional wave equation

$$
\partial_t^2u=\partial_x^2u.
$$

For initial position $f$ and velocity $g$, the d'Alembert solution is

$$
u(t,x)=\frac{f(x+t)+f(x-t)}2
+\frac12\int_{x-t}^{x+t}g(s)\,ds.
$$

Assuming $f$ has first and second derivatives and $g$ is $C^1$, the
formula is proved to satisfy the wave equation for every $(t,x)$, with
$u(0,x)=f(x)$ and $\partial_tu(0,x)=g(x)$. The proof uses the fundamental
theorem of calculus and the chain rule; it is a genuine PDE theorem, not a
citation.

The energy of a solution on an interval $[0,L]$ is

$$
E(t)=\frac12\int_0^L
\left(u_t^2+u_x^2\right)dx.
$$

For homogeneous Dirichlet data, differentiation under the integral and
integration by parts give

$$
\frac{dE}{dt}=0.
$$

Vanishing energy forces $u_t=0$ and $u_x=0$, and hence $u$ is constant in
time; with zero initial data it vanishes. This gives zero-data uniqueness in
the interior and, with the Dirichlet endpoints, on the closed interval.
Applying the same argument to the difference of two solutions gives
general-data uniqueness for solutions with the same Cauchy and boundary data.

The construction extends to a three-dimensional spatial box. The energy
$$
E(t)=\frac12\int_{\mathrm{Box}}
\left(u_t^2+|\nabla u|^2\right)d^3x
$$
is conserved for $u_{tt}=\Delta u$ under homogeneous Dirichlet data. The box
divergence theorem turns the time derivative of the energy into a boundary
flux, which vanishes. Zero energy forces $u_t=0$ and $\nabla u=0$, and time
integration gives zero-data uniqueness; the difference argument then gives
general-data uniqueness on the closed box.

This is a real Cauchy theorem in the sense that the data are arbitrary
functions with the stated differentiability, and the formula is proved to have
the required derivatives. It is deliberately narrow: the equation is linear,
constant-coefficient and posed on a box. There is no quasilinear term, no
gauge, no constraint propagation and no curved spatial geometry. It is a model
of the reduced wave equations, not a proof of local existence for the Einstein
equations.

On top of the scalar wave model, the linearized Einstein equations in wave
gauge are represented by a perturbation $h$ with
$\Box\bar h_{\mu\nu}=0$, where
$\bar h_{\mu\nu}=h_{\mu\nu}-\tfrac12\eta_{\mu\nu}h$. The transverse–traceless
plane wave is a concrete instance. The manifold-level derivation of the
linearized Einstein equations from a gauge choice remains open.

## 5. The reduced Einstein development

The wave model of the previous section is linear with constant coefficients.
The first nonlinear instance of the full chain—data, reduced equation, gauge
recovery, full field equations—is the isotropic family. Write $a$ for the
scale factor of a spatially flat slicing and $\Lambda$ for the cosmological
constant; the reduced Einstein equation is

$$
2aa''+(a')^2=\Lambda a^2 .
$$

**Existence and uniqueness.** Given an initial scale factor $a_0\neq0$ and
expansion rate $v_0$ satisfying the Hamiltonian constraint
$3v_0^2=\Lambda a_0^2$, there is a radius $\delta>0$ and a scale factor on
$(-\delta,\delta)$ with $a(0)=a_0$ and $a'(0)=v_0$ that solves the reduced
equation; and two solutions of the reduced equation on a common interval that
stay in the same safe neighbourhood of the shared initial point and agree there
at $t=0$ coincide. Constraint propagation then turns the reduced solution into a
solution of the full four-dimensional Einstein equations at every regular chart
point. This is one symmetric family, not the general theorem, but it is a
nonlinear instance of the whole chain, with no analytic input left open.

The reduced equation is not restricted to flat slices: with spatial curvature
$k$ it reads $2aa''+(a')^2+k=\Lambda a^2$, and the same local existence and
same-gauge uniqueness hold for every $k$, with the safe ball around the initial
data unchanged. Constraint propagation carries the curvature term: the weighted
Hamiltonian constraint $a\,(3(a')^2+3k-\Lambda a^2)$ has zero derivative, so an
initially satisfied constraint stays satisfied and the full four-dimensional
Einstein equations of the curved metric follow at every regular chart point.
Curved data therefore have a development exactly as flat data do, with
$3v_0^2+3k=\Lambda a_0^2$ replacing $3v_0^2=\Lambda a_0^2$, and the curvature
that enters the constraint is derived, ${}^{3}R=6k/a^2$, not assumed.

The exact curved instance is the Milne slicing: `a(t) = 1 + t` with `k = -1`
and `Λ = 0` has `3(a')^2 + 3k = 0` at `t = 0`, satisfies the reduced equation
identically, and its full four-dimensional Einstein tensor vanishes. The
numerical pass confirms both the vanishing field equations and the constraint
relation for this metric to $1.0\times10^{-6}$, so a curved, constraint-
satisfying development is checked end to end rather than only in existence.

Two further families show that the construction does not depend on isotropy or
on homogeneity.

The first genuinely anisotropic data are also solved. On the flat 3-metric, a
diagonal extrinsic curvature $K_{ij}=-p_i\delta_{ij}$ has trace
$-(p_1+p_2+p_3)$ and square $p_1^2+p_2^2+p_3^2$, so the Hamiltonian constraint
vanishes exactly when the Kasner conditions $\sum p_i=\sum p_i^2=1$ hold, and
the momentum constraint vanishes because the data do not depend on the spatial
coordinates. The diagonal Bianchi I metric
$a_i(t)=(1+t)^{p_i}$ with $K_{ij}=-(p_i/(1+t))h_{ij}$ is the exact vacuum
development of those data: its Einstein tensor vanishes identically, and the
numerical pass reproduces the extrinsic curvature, its trace, the kinetic
combination and the vanishing Hamiltonian value to $1.7\times10^{-8}$. It also
checks the development as a flow rather than as a sequence of slices: the closed
form is differentiated in time and matched against the computed extrinsic
curvature, confirming that the metric shears against twice the extrinsic
curvature and that the mixed extrinsic curvature is carried along its own trace,
to $2.2\times10^{-9}$. The data
are not symmetric under any spatial rotation unless the exponents coincide, so
the symmetric ansatz is no longer what makes the development work.

The first data whose spatial dependence is not radial are recorded as well. On
the chart the conformal factor `s = 1 + x` gives the metric `h = s^4 δ`; its
Ricci tensor is `diag(4, -2, -2)/s^2`, so the slice is curved, while its scalar
curvature vanishes identically. With vanishing extrinsic curvature the momentum
constraint is trivial and the Hamiltonian value is exactly zero, so these are
vacuum constraint data at a moment of time symmetry whose spatial geometry is
neither flat nor homogeneous. The numerical pass recovers the Einstein tensor
`diag(0, 4, -2, -2)/s^2` to $8.0\times10^{-8}$ and confirms the vanishing
scalar curvature to $1.5\times10^{-7}$, so the constraint is checked on data
whose curvature does not vanish, rather than on a flat control.

What still separates this from the theorem is the non-symmetric case in full
generality. The anisotropic data are spatially homogeneous, so the reduced
equations they satisfy are ordinary differential equations in time; the planar
data drop homogeneity but sit at a moment of time symmetry, so the development
they need is precisely what the local existence theorem has to supply.

## 6. Numerical checks of the data

Every quantitative claim above is evaluated independently in double precision.
The pass computes the coordinate-time extrinsic curvature of each slicing from
central differences of the metric, and compares the ADM data with their closed
forms:

| Data | largest deviation |
| --- | --- |
| Flat expanding slicing, $\max|K_{ij}+aa'\delta_{ij}|$, $|\operatorname{tr}K+3a'/a|$, $|(\operatorname{tr}K)^2-K_{ij}K^{ij}-6(a'/a)^2|$ | $1.263\times10^{-7}$ |
| Curved expanding slicing $k=0.3$, the same checks plus $|2G_{tt}-{}^{3}R-(\operatorname{tr}K)^2+K_{ij}K^{ij}|$ | $9.399\times10^{-7}$ |
| Vacuum Milne slicing $a=1+t$, $k=-1$, the same checks | $9.993\times10^{-7}$ |
| Anisotropic Kasner data, $|K+p/(1+t)\,h|$, $|\operatorname{tr}K+1/(1+t)|$, $|K_{ij}K^{ij}-1/(1+t)^2|$, $|2G_{tt}|$ | $1.658\times10^{-8}$ |
| Kasner flow, $|\partial_t h_{ij}+2K_{ij}|$, $|\partial_tK^i{}_j-(\operatorname{tr}K)K^i{}_j|$ | $2.223\times10^{-9}$ |
| Conformally flat planar slice, $|2G_{tt}-{}^{3}R|$ and $|G_{ij}-\mathrm{diag}(0,4,-2,-2)/(1+x)^2|$ | $8.000\times10^{-8}$ |

The planar row is the one that rules out a vacuous check: the constraint value is
zero while the curvature itself is of order one, so a flat slice would not pass
it. The Kasner row does the same for anisotropy, and the flow row shows that the
development is checked as a family of slices rather than slice by slice. The
pass also confirms the vanishing scalar curvature of the planar slice to
$1.5\times10^{-7}$.

These numbers test the implementation against the mathematics. They are not
evidence for the theorems, and finite differences say nothing about an analytic
solution.

## 7. What the initial-value problem still lacks

Three things separate this account from an existence theorem for arbitrary data.

* **The constraints are checked, not solved.** A general solution of the
  Hamiltonian and momentum constraints on a compact three-manifold requires
  elliptic theory that is not available here. The conformal method reduces the
  problem to a scalar equation, and the slices above are the cases in which that
  equation has a known solution.
* **Existence is established for symmetric and time-symmetric families only.**
  The isotropic development is nonlinear but homogeneous; the Bianchi I
  development is anisotropic but homogeneous; the planar slice is inhomogeneous
  but at a moment of time symmetry, so its evolution is exactly what is missing.
  The general case is a quasilinear hyperbolic system in three space dimensions.
* **Propagation is proved only where the reduction is explicit.** Gauge recovery
  and constraint propagation are established for the isotropic family at every
  spatial curvature. For non-symmetric data there is nothing yet to propagate.

The three deficiencies are the same three layers that the Choquet–Bruhat–Geroch
theorem supplies, stated there as objects to be built rather than as gaps in this
account. The third account gives that decomposition and the order in which the
layers have to be constructed.

## 8. Reproducibility

The development is machine-checked: every statement that is asserted as
established is proved from its hypotheses, and the logical basis is that of the
standard foundations of mathematics. Where an analytic input is not proved —
the general elliptic solution of the constraints — it is named as an input
rather than assumed silently. An independent numerical pass evaluates the same
tensors in double precision and reproduces the closed forms to the stated
accuracy, including the extrinsic curvature of the expanding slices and the two
constraint combinations it enters. The per-statement status and the engineering details of the check are
maintained with the source and are not part of this account.

The mathematical content is the content of this account; the numerical pass is a
cross-check, not a substitute for proof.

## 9. What is not claimed

- No local existence theorem for the non-symmetric four-dimensional
  quasilinear Einstein equations in $H^s(\mathbb{R}^3)$. The established
  existence results are the linear wave model, the reduced isotropic family at
  every spatial curvature, the anisotropic Bianchi I family and the exact
  Milne development.
- No solution of the general constraint equations. The constraints are checked
  on explicit data, and their reductions are recorded; they are not solved.
- No maximal development, and no uniqueness beyond the same-gauge statement for
  the isotropic family.
- No claim that the numerical agreement is evidence for existence. It tests the
  closed forms against an independent computation.

## 10. Conclusion

The initial-value problem is formalisable in layers, and this account
establishes the first three layers of that problem: the constraints on explicit data, a linear Cauchy
theorem with an energy uniqueness argument, and nonlinear developments for the
isotropic family at every curvature, its vacuum member, the anisotropic Bianchi~I
family and a time-symmetric inhomogeneous slice. Each of these is a complete
instance of the chain from data to development; none of them is the general
theorem, and the account says so in the places where a reader might otherwise
infer it.

What remains is exactly the quasilinear step: arbitrary constraint data, in a
gauge, with existence and uniqueness at finite regularity. That step is the
content of the Choquet–Bruhat–Geroch theorem, and the third account states it
and measures how far the present development reaches towards it.

## References

1. Y. Choquet-Bruhat, R. Geroch. *Global aspects of the Cauchy problem in general relativity.* Comm. Math. Phys. 14 (1969) 329–335. doi:10.1007/BF01645389. No arXiv version.
2. J. Sbierski. *On the existence of a maximal Cauchy development for the Einstein equations — a dezornification.* arXiv:1309.7591 (2013).
3. A. D. Rendall. *Theorems on existence and global dynamics for the Einstein equations.* Living Rev. Relativ. 8 (2005) 6. arXiv:gr-qc/0505133.
4. Y. Choquet-Bruhat. *Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires.* Acta Math. 88 (1952) 141–225. doi:10.1007/BF02392131. No arXiv version.
5. R. M. Wald. *General Relativity.* University of Chicago Press, 1984.
6. A. Vergara Gil. *The Einstein Field Equations, Formalised.* First account of the series, 2026.
7. P. T. Chruściel. *Cauchy problems for the Einstein equations: an introduction.* Lecture notes, 2018. https://homepage.univie.ac.at/piotr.chrusciel/teaching/Cauchy/Roscoff.pdf
8. Y. Choquet-Bruhat. *General Relativity and the Einstein Equations.* Oxford Mathematical Monographs, Oxford University Press, 2009.
9. Y. Choquet-Bruhat. *Beginnings of the Cauchy problem.* arXiv:1410.3490 (2014).
10. A. Vergara Gil. *The Choquet–Bruhat–Geroch Theorem.* Third account of the series, 2026.
11. A. Vergara Gil. *Modified Theories of Gravity, Formalised.* Fourth account of the series, 2026.
