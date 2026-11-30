module

public import Erdos122.Tau.MRTStatement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Order.Interval.Finset.Nat

import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem

/-!
# Short exponential sums of multiplicative functions

The corrected Matomäki–Radziwiłł–Tao estimate with natural cutoffs and an
explicit lower bound on the squared pretentious distances.
-/

public section

namespace Erdos122.Tau

open scoped BigOperators ComplexConjugate
open MeasureTheory

/-- Theorem 1.7 of Kaisa Matomäki, Maksym Radziwiłł and Terence Tao,
*An averaged form of Chowla's conjecture* (2015), in its corrected form
(arXiv:1503.05121v3). The real frequency `α` stays fixed throughout the integral.
The Lean proof uses OpenAI's `OAI.TwoPointCorrelations.mrtShortExponentialInput`
from `openai/math` at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. -/
theorem mrt_short_exponential :
    ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
      ∀ (b : ℕ → ℂ),
        (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → b (m * n) = b m * b n) →
        (∀ n : ℕ, 0 < n → ‖b n‖ ≤ 1) →
        ∀ M : ℝ,
          (∀ q : ℕ, 0 < q →
            (q : ℝ) ≤ min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ)))
              ((Real.log (H : ℝ)) ^ (5 : ℕ)) →
            ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
              M ≤ ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
                (1 - (b p * conj (χ (p : ZMod q) *
                  Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) /
                    (p : ℝ)) →
          ∀ α : ℝ,
            (∫ y in (0 : ℝ)..(X : ℝ),
              ‖∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
                b n * Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
              C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) +
                (Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
                  (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ)))) := by
  exact OAI.TwoPointCorrelations.mrtShortExponentialInput

/-- The vendored MRT estimate expressed in the divisor-window interface. -/
theorem mrt_statement_proved : MRTStatement := mrt_short_exponential

end Erdos122.Tau
