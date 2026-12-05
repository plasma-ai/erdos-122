# PrimeNumberTheoremAnd source provenance

The 14 Lean modules in this directory derive from
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0)
at commit `c39a751132c88b6e8080b74c74023fd95b3d8be0` (2026-09-30), by Alex
Kontorovich, Terence Tao, and the other contributors recorded upstream. They
are distributed under the Apache License 2.0, whose full text is in
[LICENSE](LICENSE). Each was changed for this project, as described below, and
carries a comment saying so. `FILES.txt` lists them.

Thirteen of them supply the `PrimeNumberTheoremAnd.Erdos970` imports of the
OpenAI MRT proof. They are taken from the compatibility patch
[`lean/patches/PrimeNumberTheoremAnd-lean4341.patch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches/PrimeNumberTheoremAnd-lean4341.patch)
of openai/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, which pins
PrimeNumberTheoremAnd at the commit above. The patch adds modules derived from
upstream under `PrimeNumberTheoremAnd/Erdos970/`, in the namespace `Erdos970`.
Twelve of the thirteen derive from the upstream module of the same name under
`PrimeNumberTheoremAnd/`, and `MertensClassical` derives from
`PrimeNumberTheoremAnd/IEANTN/Mertens.lean`. This directory keeps the patch's
module paths. The patch also adds the tactic module
`Erdos970.Tactic.AdditiveCombination`, which this port replaces with Mathlib
imports.

The fourteenth, `Erdos970/MediumPNT.lean`, is ported from upstream's
[`PrimeNumberTheoremAnd/MediumPNT.lean`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/MediumPNT.lean)
at the same commit, Git blob `6e0fd097b359af75008b09b604ae37d75af2ea39`. Its
conditional contour theorem `GenStrengthPNT` takes quantitative bounds for the
zeta logarithmic derivative and yields a prime number theorem whose error
depends on the width of the zero-free region.
`Erdos122.Analytic.PrimeNumberTheorem` applies it with the bounds from
`Erdos122.Analytic.ZeroFreeRegion` to supply the classical error term for the
OpenAI port in `vendor/OAI/`.

## Changes

The upstream source pins Lean `v4.34.0`, and this project pins Lean and
Mathlib `v4.36.0`. All 14 modules use the module system: in each, the
first keyword is `module`, imports use `public import`, and the definitions are
exposed with `@[expose] public section`. `Auxiliary` keeps Michael Stoll's
copyright header from upstream `PrimeNumberTheoremAnd/Auxiliary.lean`, which
the OpenAI patch omits. The `PrimeNumberTheoremAnd` library in `lakefile.toml`
sets `backward.privateInPublic` and disables its migration warning, so that
exposed definitions can still refer to upstream's private helpers.

The port makes these further changes to the patch modules:

- `EulerMaclaurin` imports `Mathlib.MeasureTheory.Function.Floor`
  directly so `fun_prop` sees the floor lemma.
- `MertensClassical` imports the renamed
  `Mathlib.Analysis.SpecialFunctions.Integrability.Log` and directly
  imports `Mathlib.Algebra.Order.Floor.Semifield`,
  `Mathlib.Algebra.Order.Star.Real`, and
  `Mathlib.Analysis.CStarAlgebra.Classes`. Its indicator-integrability
  rewrite supplies `measurableSet_Ici.nullMeasurableSet` to
  `integrableOn_indicator_iff` and `.rfl` to `ae_eq_set_inter`.
  `tsum_primes_eq_tsum_ite` applies `tsum_subtype` to the set
  `{p | p.Prime}` and ends after `simp`.
- `MellinCalculus` passes `Smeas.nullMeasurableSet` to
  `Integrable.piecewise` and `SsubT.eventuallySubset` to
  `Measure.restrict_mono'`.
- `ResidueCalcOnRectangles` replaces its single call to the retired
  `additive_combination` tactic with
  `linear_combination (norm := module)` on the same hypotheses.
  It directly imports `Mathlib.Tactic.LinearCombination` and
  `Mathlib.Tactic.Module`, which replace the dependency on
  `Erdos970.Tactic.AdditiveCombination`.
- `ZetaBounds` directly imports `Mathlib.Analysis.PSeriesComplex` and
  qualifies both uses of `Complex.summable_one_div_nat_cpow`. Its
  `isOpen_aux` first rewrites with `Set.ofPred_and`.

The port places `MediumPNT` at `PrimeNumberTheoremAnd/Erdos970/MediumPNT.lean`,
beside the patch modules it imports in place of their upstream counterparts,
and moves its declarations after the `Chebyshev` section into the `Erdos970`
namespace. It omits the blueprint annotations, the medium-strength corollary
`MediumPNT` with its supporting lemmas `LogDerivZetaBoundedAndHoloGen` and
`LogDerivZetaBoundedAndHolo99`, and the abbreviation `ChebyshevPsi`, which no
other declaration uses. It qualifies `MeasureTheory`, adapts two interval
rewrites, and adds the private lemma `logDerivZetaHolomorphicSmallT`, which
restricts the existing small-height holomorphy rectangle to a positive left
endpoint. It obtains the positivity of `ε` near zero from `tendsto_id` and
passes `Ioo_subset_Ioi_self.eventuallySubset` to `setIntegral_mono_set`.

No `sorry`, `axiom`, or heartbeat option was added.
