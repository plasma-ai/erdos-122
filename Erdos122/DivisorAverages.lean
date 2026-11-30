module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Mean bounds for divisor sums

A divisor contributes only at its multiples. For reciprocal weights, their
frequencies turn the mean bound into a tail of the reciprocal-square sum.
-/

@[expose] public section

namespace Erdos122

open Finset

/-- Count multiples of each divisor before summing its nonnegative weight. -/
theorem sum_weighted_multiples_le (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ D, 0 ≤ w d) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ D, if d ∣ n then w d else 0) ≤
      (N : ℝ) * ∑ d ∈ D, w d / (d : ℝ) := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hinterval : Icc 1 N = Ioc 0 N := by
    ext n
    simp only [mem_Icc, mem_Ioc, Nat.succ_le_iff]
  rw [hinterval, ← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  calc
    ((N / d : ℕ) : ℝ) * w d ≤ ((N : ℝ) / (d : ℝ)) * w d :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (hw d hd)
    _ = (N : ℝ) * (w d / (d : ℝ)) := by rw [div_mul_eq_mul_div, mul_div_assoc]

/-- The tail of a finite reciprocal-square sum is bounded by the reciprocal
of the cutoff. -/
theorem sum_inv_sq_tail_le (K N : ℕ) (hK : 0 < K) :
    (∑ d ∈ Ioc K N, (d : ℝ)⁻¹ ^ 2) ≤ (K : ℝ)⁻¹ := by
  by_cases h : K ≤ N
  · simp_rw [inv_pow]
    exact (sum_Ioc_inv_sq_le_sub hK.ne' h).trans
      (sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  · rw [Ioc_eq_empty (by omega), sum_empty]
    exact inv_nonneg.mpr (Nat.cast_nonneg K)

end Erdos122
