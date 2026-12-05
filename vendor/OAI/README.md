# OAI source provenance

The 792 Lean modules in this directory, 82,955 lines upstream, are taken from
the `lean/` directory of
[openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean)
at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, at the same paths under
`lean/`. As
[recorded upstream](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/README.md),
they were produced by an internal OpenAI model. They are distributed under the
Apache License 2.0, whose full text is in [LICENSE](LICENSE). Each was changed
for this project, as described below, and carries a comment saying so.
`FILES.txt` lists them.

They are the import closure of
[`OAI.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/TwoPoint/ShortIntervals/MRTInputsTheorem.lean),
not the whole upstream library, and keep their upstream module names. That
module proves the corrected short exponential-sum estimates of Matomäki,
Radziwiłł and Tao ([arXiv:1503.05121v3](https://arxiv.org/abs/1503.05121v3))
in the forms `mrtShortExponentialInput` and `mrtLiouvilleShortInput`.

OpenAI's proof imports
[StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69)
at commit `2f5835c322314f55f1026ec2f139d704b7c45c69`, which has no license.
This port replaces that import with independently written proofs in
`Erdos122/Analytic/`, which keep the names and statements of the StrongPNT
declarations that OpenAI's code uses. Their prime number theorem uses the
Apache-licensed conditional contour theorem of PrimeNumberTheoremAnd, vendored
in `vendor/PrimeNumberTheoremAnd/`.

## Changes

Upstream pins Lean `v4.34.1`. This project pins Lean and Mathlib
`v4.36.0`.

All 792 modules use the module system: each begins with `module`, imports with
`public import`, and opens an `@[expose] public section` after the imports.
This preserves upstream's transitive visibility and definition unfolding.
Twenty modules, five under `EgyptianFractions/` and fifteen under
`Jacobsthal/`, keep upstream's import of all of Mathlib, as
`public import Mathlib`. The `OAI` library in `lakefile.toml` sets
`backward.privateInPublic` and disables its migration warning, so that exposed
definitions can still refer to upstream's private helpers.

The port changes these proofs for Lean and Mathlib `v4.36.0`:

- `Halasz/HalaszCircleWindow` passes
  `measurableSet_closedBall.nullMeasurableSet`, and `Halasz/HalaszTorusWindow`
  passes `(halasz_torus_window_measurable_set δ).nullMeasurableSet`, to
  `MemLp.indicator`.
- `ShortIntervals/MRTLogWindow` passes
  `measurableSet_Ico.nullMeasurableSet` to `memLp_indicator_const`.
- `ShortIntervals/MRTCorrectionEuler` proves indicator nonnegativity by
  splitting on membership in `Nat.smoothNumbers N`.
- `Jacobsthal/Sieve/EulerProductRatio` raises the heartbeat limit to
  400,000 for `int_mem_primeResidueSet`.
- `Halasz/HalaszPrimePowerCongruences`, `Halasz/HalaszPrimePowerSums`,
  `Halasz/HalaszVinogradovDiagonal` and `ShortIntervals/MRTDyadicPrefix` name
  the case of `Nat.strong_induction_on` `ind`.
- `Jacobsthal/Estimates/RealCriticalPoints` marks `criticalPoints`,
  `criticalAbscissae`, `exceptionalPoints` and `exceptionalAbscissae`
  noncomputable, and `Jacobsthal/Probability/RealExceptionalMarks` marks
  `realExceptionalAbscissae` noncomputable.
- `ShortIntervals/MRTCharacterHarmonic` passes the exponent `-1` to
  `DifferentiableAt.ofReal_cpow_const` and `Complex.deriv_ofReal_cpow_const`.
- `Halasz/HalaszStationaryPhase` states the type of the membership hypothesis
  in its nonvanishing proof for `halaszLogSlope`.

Six modules import the proofs in `Erdos122/Analytic/` in place of StrongPNT:

- `Fourier/ModFiveLogDerivative` and `ShortIntervals/MRTCharacterDisk`
  import `Erdos122.Analytic.DiskLogDerivative` for the finite zero sums.
  `MRTCharacterDisk` also keeps `Mathlib.Analysis.PSeriesComplex` in the
  public closure for the Hurwitz continuation proof.
- `Fourier/ModFiveHighZeros` and `ShortIntervals/MRTCharacterHighZeros`
  import `Erdos122.Analytic.ZetaLogDerivative` for the one-line zeta bounds.
  `ModFiveHighZeros` also keeps `Mathlib.Analysis.Real.Pi.Bounds` in the
  public closure for the smoothed contour proof.
- `Fourier/ModFivePrincipalPsi` and `Jacobsthal/Primes/HighPrimeRemoval`
  import `Erdos122.Analytic.PrimeNumberTheorem` for the Chebyshev sum and the
  classical prime number theorem error term.

No `sorry` or `axiom` was added, and the heartbeat raise above is the only
option added to a module.
