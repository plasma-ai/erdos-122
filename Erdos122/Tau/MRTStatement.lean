module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# The short exponential sum input for the divisor function

This is the natural-cutoff version of corrected Matomäki–Radziwiłł–Tao
Theorem 1.7. The distance premise supplies a common lower bound for the
squared distances over the permitted characters and heights.
-/

@[expose] public section

namespace Erdos122.Tau

open scoped ComplexConjugate

/-- Multiplicativity on coprime positive arguments. -/
def Multiplicative (b : ℕ → ℂ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → b (m * n) = b m * b n

/-- The short exponential sum only uses the bound on positive arguments. -/
def OneBounded (b : ℕ → ℂ) : Prop := ∀ n : ℕ, 0 < n → ‖b n‖ ≤ 1

/-- The additive character `exp(2πiαn)`. -/
noncomputable def additiveCharacter (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Sum over `y < n ≤ y + H` for the nonnegative starts in the integral. -/
noncomputable def shortExponentialSum (b : ℕ → ℂ) (H : ℕ) (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (Nat.floor y + 1) (Nat.floor (y + (H : ℝ))),
    b n * additiveCharacter α n

/-- The integral of the norm of the short sum at a fixed frequency. -/
noncomputable def shortExponentialIntegral (b : ℕ → ℂ) (X H : ℕ) (α : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(X : ℝ), ‖shortExponentialSum b H α y‖

/-- The character-modulus cutoff in corrected MRT Theorem 1.7. -/
noncomputable def mrtModulusCutoff (X H : ℕ) : ℝ :=
  min ((Real.log (X : ℝ)) ^ (1 / (125 : ℝ))) ((Real.log (H : ℝ)) ^ (5 : ℕ))

/-- The length- and scale-dependent error in the short exponential sum estimate. -/
noncomputable def mrtShortError (X H : ℕ) : ℝ :=
  Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) +
    (Real.log (X : ℝ)) ^ (-1 / (700 : ℝ))

/-- The primes at most `N`. -/
def primesUpTo (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime

/-- The square of the pretentious distance up to `N`. -/
noncomputable def squaredDistance (f g : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, (1 - (f p * conj (g p)).re) / (p : ℝ)

/-- The twist `χ(n) n^(it)`, used at primes in the distance. -/
noncomputable def characterTwist {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The uniform squared-distance premise in corrected MRT Theorem 1.7. -/
def MRTDistanceLowerBound (b : ℕ → ℂ) (X H : ℕ) (M : ℝ) : Prop :=
  ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ mrtModulusCutoff X H →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (X : ℝ) →
      M ≤ squaredDistance b (characterTwist χ t) X

/-- The natural-cutoff short exponential sum estimate with a distance lower bound. -/
def MRTStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X →
    ∀ (b : ℕ → ℂ), Multiplicative b → OneBounded b →
      ∀ M : ℝ, MRTDistanceLowerBound b X H M → ∀ α : ℝ,
        shortExponentialIntegral b X H α ≤
          C * (H : ℝ) * (X : ℝ) * (Real.exp (-M / 20) + mrtShortError X H)

end Erdos122.Tau
