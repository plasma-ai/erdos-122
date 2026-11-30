module

public import Erdos122.DivisorAverages
public import Erdos122.RatioApprox
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Periodic approximation for the divisor sum

The normalized divisor sum is the sum of the reciprocals of the divisors.
Keeping only the divisors up to `D` gives a periodic approximation. Double
counting the omitted divisors bounds the mean error by `1 / D`.
-/

@[expose] public section

open Finset

namespace Erdos122

/-- The divisor sum includes the input itself. -/
theorem sigma_ge_self (n : ℕ) : (n : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
  exact_mod_cast (show n ≤ ArithmeticFunction.sigma 1 n by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact Nat.le_add_left _ _)

private theorem sigma_ratio_eq {n : ℕ} (hn : 0 < n) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
  rw [ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d hd
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hdR, div_eq_mul_inv,
    mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ hnR, mul_one]

private noncomputable def sigmaTrunc (D n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, if d ∣ n then (d : ℝ)⁻¹ else 0

private theorem sigmaTrunc_nonneg (D n : ℕ) : 0 ≤ sigmaTrunc D n := by
  apply sum_nonneg
  intro d _
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg d)
  · exact le_rfl

private theorem sigmaTrunc_periodic (D : ℕ) : Function.Periodic (sigmaTrunc D) D.factorial := by
  intro n
  apply sum_congr rfl
  intro d hd
  have hd' := mem_Icc.mp hd
  simp only [← Nat.dvd_add_iff_left (Nat.dvd_factorial hd'.1 hd'.2) (m := n)]

private theorem sigmaTrunc_error {D N n : ℕ} (hn : n ∈ Icc 1 N) :
    |(ArithmeticFunction.sigma 1 n : ℝ) / n - sigmaTrunc D n| =
      ∑ d ∈ Ioc D N, if d ∣ n then (d : ℝ)⁻¹ else 0 := by
  have hn' := mem_Icc.mp hn
  have hn0 : n ≠ 0 := Nat.ne_zero_of_lt hn'.1
  have hsmall : n.divisors.filter (fun d => d ≤ D) = (Icc 1 D).filter (fun d => d ∣ n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hD⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn'.1, hD⟩, hd⟩
    · rintro ⟨⟨_, hD⟩, hd⟩
      exact ⟨⟨hd, hn0⟩, hD⟩
  have hlarge : n.divisors.filter (fun d => ¬ d ≤ D) = (Ioc D N).filter (fun d => d ∣ n) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨hd, _⟩, hD⟩
      exact ⟨⟨hD, (Nat.le_of_dvd hn'.1 hd).trans hn'.2⟩, hd⟩
    · rintro ⟨⟨hD, _⟩, hd⟩
      exact ⟨⟨hd, hn0⟩, hD⟩
  have hnonneg : (0 : ℝ) ≤ ∑ d ∈ (Ioc D N).filter (fun d => d ∣ n), (d : ℝ)⁻¹ :=
    sum_nonneg (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg d))
  rw [sigma_ratio_eq hn'.1,
    ← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D) (fun d => (d : ℝ)⁻¹),
    hsmall, hlarge, sum_filter, ← sigmaTrunc, add_sub_cancel_left, abs_of_nonneg hnonneg,
    sum_filter]

/-- The normalized divisor sum has arbitrarily accurate periodic approximations
in initial-segment mean. -/
theorem sigma_periodicApprox : PeriodicApprox (fun n => (ArithmeticFunction.sigma 1 n : ℝ)) := by
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt ε⁻¹
  have hDpos : (0 : ℝ) < D := (inv_pos.mpr hε).trans hD
  have hDinv : (D : ℝ)⁻¹ ≤ ε := ((inv_lt_comm₀ hDpos hε).mpr hD).le
  refine ⟨D.factorial, sigmaTrunc D, Nat.factorial_pos D, sigmaTrunc_periodic D,
    sigmaTrunc_nonneg D, fun N => ?_⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Ioc D N, if d ∣ n then (d : ℝ)⁻¹ else 0 :=
      sum_congr rfl (fun _ hn => sigmaTrunc_error hn)
    _ ≤ (N : ℝ) * ∑ d ∈ Ioc D N, (d : ℝ)⁻¹ / (d : ℝ) :=
      sum_weighted_multiples_le N _ _ (fun d _ => inv_nonneg.mpr (Nat.cast_nonneg d))
    _ = (N : ℝ) * ∑ d ∈ Ioc D N, (d : ℝ)⁻¹ ^ 2 := by
      simp only [div_eq_mul_inv, pow_two]
    _ ≤ (N : ℝ) * (D : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le D N (Nat.cast_pos.mp hDpos))
        (Nat.cast_nonneg N)
    _ ≤ ε * (N : ℝ) := by
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hDinv (Nat.cast_nonneg N)

/-- The small-ratio exceptional set is empty for the divisor sum. -/
theorem sigma_smallRatioTail : SmallRatioTail (fun n => (ArithmeticFunction.sigma 1 n : ℝ)) := by
  classical
  intro ε hε
  refine ⟨1, zero_lt_one, 0, fun N _ => ?_⟩
  have h : (Icc 1 N).filter (fun n => (ArithmeticFunction.sigma 1 n : ℝ) < 1 * (n : ℝ)) = ∅ := by
    refine filter_eq_empty_iff.mpr (fun n _ => ?_)
    simpa only [one_mul] using not_lt_of_ge (sigma_ge_self n)
  rw [h, card_empty, Nat.cast_zero]
  exact mul_nonneg hε.le (Nat.cast_nonneg N)

end Erdos122
