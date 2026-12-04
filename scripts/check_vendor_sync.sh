#!/usr/bin/env bash
# Fail if the vendored copy of the Physlib `gravity` branch has drifted.
#
# `gravitation/vendor/` is a temporary, byte-for-byte copy of the PhyslibAlpha
# subtrees at the commit recorded in `gravitation/vendor/REVISION`:
#
#   PhyslibAlpha/Relativity/General/   -> Gravitation/Relativity/General/
#   PhyslibAlpha/Relativity/Metrics/   -> Gravitation/Relativity/Metrics/
#   PhyslibAlpha/Relativity/Modified/  -> Gravitation/Relativity/Modified/
#   PhyslibAlpha/Relativity/Tensors/   -> Gravitation/Relativity/Tensors/
#   PhyslibAlpha/Cosmology/            -> Gravitation/Cosmology/
#   PhyslibAlpha/Mathematics/          -> Gravitation/Mathematics/
#
# Only the files the vendored closure actually reaches are copied, so the
# `Tensors` and `Mathematics` subtrees are allow-listed rather than taken whole.
# Modules that this repository keeps as local shadows (same namespace, newer or
# locally-extended body) are skipped, and their imports are redirected to the
# local module: those redirects are reversed below before comparing.
#
# Import lines are rewritten from `PhyslibAlpha.*` to `Gravitation.*` so the
# modules do not collide with the dependency's own library globs.  No local
# compatibility patch is applied: the branch itself dropped
# `ReferenceFrame.IsMetricConserved` in `296991d`.  This script fetches the
# branch and checks both that it still points at the recorded commit and that
# every vendored Lean file equals the branch file after applying the same
# rewrites.
#
# Requires network access and git; it runs in CI before the build.
set -euo pipefail
export LC_ALL=C

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VENDOR="$ROOT/gravitation/vendor"
REVFILE="$VENDOR/REVISION"
PREFIX="PhyslibAlpha/Relativity/General"
URL="https://github.com/BishopWolf/physlib.git"

if [ ! -f "$REVFILE" ]; then
  echo "FAIL: $REVFILE is missing"
  exit 1
fi
BRANCH="$(sed -n 's/^branch:[[:space:]]*//p' "$REVFILE" | tr -d '[:space:]')"
REV="$(sed -n 's/^commit:[[:space:]]*//p' "$REVFILE" | tr -d '[:space:]')"
BRANCH="${BRANCH:-gravity}"
if [ -z "$REV" ]; then
  echo "FAIL: no commit recorded in $REVFILE"
  exit 1
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
git init -q "$TMP/repo"
git -C "$TMP/repo" remote add origin "$URL"

if ! git -C "$TMP/repo" fetch -q --depth 1 origin "$BRANCH" 2>/dev/null; then
  echo "FAIL: cannot fetch $URL branch $BRANCH"
  echo "      the branch may have been merged and deleted; re-vendor or migrate"
  exit 1
fi
TIP="$(git -C "$TMP/repo" rev-parse FETCH_HEAD)"
if [ "$TIP" != "$REV" ]; then
  echo "FAIL: $BRANCH tip is $TIP, vendored copy is at $REV"
  echo "      re-vendor the new commits (gravitation/vendor/README.md) or update"
  echo "      gravitation/vendor/REVISION if the difference is intentional"
  git -C "$TMP/repo" fetch -q --depth 1 origin "$REV" 2>/dev/null || true
  if git -C "$TMP/repo" cat-file -e "$REV^{commit}" 2>/dev/null; then
    git -C "$TMP/repo" diff --stat "$REV" FETCH_HEAD -- "$PREFIX" || true
  fi
  exit 1
fi

declare -A EXPECTED
# Upstream now ships modules that duplicate the local top-level modules of the
# same name (the gravity branch has converged with this development); they are
# kept local and excluded from the vendored copy, exactly like the already-merged
# IncompressibleSphere.
declare -A SKIP=(
  # Shadowed by local modules of the same API (kept in Gravitation/, imported
  # through the redirects below); the local copy is the source of truth.
  ["PhyslibAlpha/Relativity/General/Bianchi/Basic.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/CauchyInterfaces.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/ChartInitialData.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/ExplicitDevelopments.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/GaugeRecovery.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/ManifoldSobolev.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/MaximalDevelopment.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/ReducedCauchy.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/ReducedWave3D.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/SobolevInitialData.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/SpaceChart.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/WaveCauchy.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/WaveEnergy.lean"]=1
  ["PhyslibAlpha/Relativity/General/InitialData/WaveEnergy3D.lean"]=1
  ["PhyslibAlpha/Relativity/General/ManifoldInterface.lean"]=1
  ["PhyslibAlpha/Relativity/General/Linearized/LinearizedWaveGauge.lean"]=1
  ["PhyslibAlpha/Relativity/General/Schwarzschild/SchwarzschildManifold.lean"]=1
  ["PhyslibAlpha/Relativity/General/Schwarzschild/KruskalSzekeres.lean"]=1
  ["PhyslibAlpha/Relativity/General/Schwarzschild/EddingtonFinkelstein.lean"]=1
  ["PhyslibAlpha/Relativity/Metrics/Conformal/ConformalDecomposition.lean"]=1
  ["PhyslibAlpha/Relativity/Modified/PPNParameters.lean"]=1
  ["PhyslibAlpha/Relativity/Modified/AqualVariation.lean"]=1
  ["PhyslibAlpha/Relativity/Modified/DiracCounting.lean"]=1
  ["PhyslibAlpha/Relativity/Modified/MondFieldTheory.lean"]=1
  ["PhyslibAlpha/Cosmology/FLRW/Perturbation.lean"]=1
)
mismatch=0

rewrite() {
  sed \
    -e 's/PhyslibAlpha\.\(Relativity\|Cosmology\|Mathematics\|ClassicalMechanics\)\./Gravitation.\1./g'
}

# Both the branch name and the local shadow name denote the same module; normalise
# either spelling to the local module before comparing.
normalize() {
  sed \
    -e 's/Gravitation\.Relativity\.General\.Bianchi\.Basic/Gravitation.Bianchi/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.CauchyInterfaces/Gravitation.CauchyInterfaces/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.ChartInitialData/Gravitation.InitialDataInterface/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.ExplicitDevelopments/Gravitation.ExplicitDevelopments/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.GaugeRecovery/Gravitation.GaugeRecovery/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.ManifoldSobolev/Gravitation.ManifoldSobolev/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.MaximalDevelopment/Gravitation.MaximalDevelopment/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.ReducedCauchy/Gravitation.ReducedCauchy/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.ReducedWave3D/Gravitation.ReducedWave3D/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.SobolevInitialData/Gravitation.SobolevInitialData/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.SpaceChart/Gravitation.Divergence3D/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.WaveCauchy/Gravitation.WaveCauchy/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.WaveEnergy3D/Gravitation.WaveEnergy3D/g' \
    -e 's/Gravitation\.Relativity\.General\.InitialData\.WaveEnergy/Gravitation.WaveEnergy/g' \
    -e 's/Gravitation\.Relativity\.General\.ManifoldInterface/Gravitation.ManifoldInterface/g' \
    -e 's/Gravitation\.Relativity\.General\.Linearized\.LinearizedWaveGauge/Gravitation.LinearizedWaveGauge/g' \
    -e 's/Gravitation\.Relativity\.General\.Schwarzschild\.SchwarzschildManifold/Gravitation.SchwarzschildManifold/g' \
    -e 's/Gravitation\.Relativity\.General\.Schwarzschild\.KruskalSzekeres/Gravitation.KruskalSzekeres/g' \
    -e 's/Gravitation\.Relativity\.General\.Schwarzschild\.EddingtonFinkelstein/Gravitation.EddingtonFinkelstein/g' \
    -e 's/Gravitation\.Relativity\.Metrics\.Conformal\.ConformalDecomposition/Gravitation.ConformalDecomposition/g' \
    -e 's/Gravitation\.Relativity\.Modified\.PPNParameters/Gravitation.PPNParameters/g' \
    -e 's/Gravitation\.Relativity\.Modified\.AqualVariation/Gravitation.AqualVariation/g' \
    -e 's/Gravitation\.Relativity\.Modified\.DiracCounting/Gravitation.DiracCounting/g' \
    -e 's/Gravitation\.Relativity\.Modified\.MondFieldTheory/Gravitation.MondFieldTheory/g' \
    -e 's/Gravitation\.Cosmology\.FLRW\.Perturbation/Gravitation.Perturbation/g'
}

check_subtree() {
  local src="$1" dest="$2" mode="$3" list="$4"
  local rel expected actual
  local -a rels=()

  if [ "$mode" = all ]; then
    mapfile -t rels < <(git -C "$TMP/repo" ls-tree -r --name-only FETCH_HEAD "$src" \
      | sed "s#^$src/##" | grep '\.lean$' | sort)
  else
    mapfile -t rels < <(printf '%s\n' "$list" | tr ',' '\n' | sed '/^$/d')
  fi

  for rel in "${rels[@]}"; do
    if [ -n "${SKIP["$src/$rel"]+x}" ]; then
      continue
    fi
    if ! git -C "$TMP/repo" cat-file -e "FETCH_HEAD:$src/$rel" 2>/dev/null; then
      continue
    fi
    EXPECTED["$dest/$rel"]=1
    expected="$TMP/expected/$dest/$rel"
    mkdir -p "$(dirname "$expected")"
    git -C "$TMP/repo" show "FETCH_HEAD:$src/$rel" | rewrite > "$expected"
    actual="$VENDOR/$dest/$rel"
    if [ ! -f "$actual" ]; then
      echo "missing from vendor: $dest/$rel"
      mismatch=1
      continue
    fi
    if ! diff -q <(normalize < "$expected") <(normalize < "$actual") >/dev/null; then
      echo "drifted from $BRANCH: $dest/$rel"
      diff -u <(normalize < "$expected") <(normalize < "$actual") | head -20 || true
      mismatch=1
    fi
  done

  while IFS= read -r actual; do
    rel="${actual#"$VENDOR/$dest/"}"
    if [ -z "${EXPECTED["$dest/$rel"]+x}" ]; then
      echo "not on $BRANCH: $dest/$rel"
      mismatch=1
    fi
  done < <(find "$VENDOR/$dest" -name '*.lean' 2>/dev/null || true)
}

check_subtree "PhyslibAlpha/Relativity/General" "Gravitation/Relativity/General" all ""
check_subtree "PhyslibAlpha/Relativity/Metrics" "Gravitation/Relativity/Metrics" all ""
check_subtree "PhyslibAlpha/Relativity/Modified" "Gravitation/Relativity/Modified" all ""
check_subtree "PhyslibAlpha/Relativity/Tensors" "Gravitation/Relativity/Tensors" allow \
  "Tensor2.lean,PerfectFluidStressEnergy.lean,Reindexing.lean,Riemann/RiemannCurvature.lean,Riemann/RiemannMetric.lean,Riemann/RiemannTensor.lean,Ricci/RicciCurvature.lean,Ricci/RicciMetric.lean,Ricci/RicciScalar.lean,Ricci/RicciTensor.lean,Einstein/EinsteinMetric.lean,Einstein/EinsteinTensor.lean,Einstein/EinsteinTensorConservation.lean,Maxwell/MaxwellFieldStrength.lean,Maxwell/MaxwellStressEnergy.lean"
check_subtree "PhyslibAlpha/Cosmology" "Gravitation/Cosmology" all ""
check_subtree "PhyslibAlpha/Mathematics" "Gravitation/Mathematics" allow \
  "Analysis/SecondDifference.lean,Calculus/CoordDeriv.lean,Calculus/MatrixDeriv.lean,GeneralizedKronecker.lean,GraphDivergence.lean"

check_subtree "PhyslibAlpha/ClassicalMechanics" "Gravitation/ClassicalMechanics" allow \
  "OrbitalMechanics/NewtonianGravity.lean"

if [ "$mismatch" -ne 0 ]; then
  echo "FAIL: the vendored copy differs from $URL $BRANCH @ $REV"
  echo "      re-copy the four subtrees, rewrite the imports, re-apply the MOND"
  echo "      patch and update gravitation/vendor/REVISION (see vendor/README.md)"
  exit 1
fi

echo "PASS: vendored copy matches $URL $BRANCH @ $REV"
