module

public import Erdos122.OmegaMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Prime reciprocal estimates and dyadic widths

The prime reciprocal sum grows without bound and is bounded by the harmonic
sum. At the dyadic cutoffs, these estimates control both the small widths and
the exceptional inputs.
-/

@[expose] public section

namespace Erdos122

open Filter
open scoped Topology

/-- The prime reciprocal sum is at most `1 + log X`, by comparison with the harmonic sum. -/
theorem primeReciprocalSum_le_one_add_log (X : ℕ) :
    primeReciprocalSum X ≤ 1 + Real.log X := by
  refine le_trans ?_ (harmonic_le_one_add_log X)
  rw [primeReciprocalSum, harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)
  intro p hp
  obtain ⟨hpX, hpPrime⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_Icc.mpr ⟨hpPrime.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hpX)⟩

/-- The prime reciprocal sum diverges as the cutoff increases. -/
theorem tendsto_primeReciprocalSum : Tendsto primeReciprocalSum atTop atTop := by
  let f : ℕ → ℝ := ({p : ℕ | p.Prime} : Set ℕ).indicator (fun p => 1 / (p : ℝ))
  have hf (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => by positivity) p
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp
    not_summable_one_div_on_primes
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun X => by
    rw [primeReciprocalSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> simp [f, hp, one_div]

/-- The variance on the starts in `[2^j, 2^(j+1))` is estimated up to this cutoff. -/
def omegaCutoff (j : ℕ) : ℕ := 2 ^ (j + 2)

/-- The center used to measure deviations of `ω` in block `j`. -/
noncomputable def omegaMean (j : ℕ) : ℝ := primeReciprocalSum (omegaCutoff j)

/-- The small width used in block `j`. -/
noncomputable def omegaWidth (j : ℕ) : ℕ := ⌈(omegaMean j) ^ (3 / 4 : ℝ)⌉₊

theorem omegaMean_nonneg (j : ℕ) : 0 ≤ omegaMean j :=
  primeReciprocalSum_nonneg _

/-- The centers of the dyadic estimates tend to infinity. -/
theorem tendsto_omegaMean : Tendsto omegaMean atTop atTop :=
  tendsto_primeReciprocalSum.comp <|
    tendsto_atTop_mono (fun j => (Nat.le_add_right j 2).trans (Nat.lt_two_pow_self).le)
      tendsto_id

/-- The small widths tend to infinity. -/
theorem tendsto_omegaWidth : Tendsto omegaWidth atTop atTop :=
  tendsto_nat_ceil_atTop.comp <| (tendsto_rpow_atTop (by norm_num)).comp tendsto_omegaMean

/-- The width divided by its block's center tends to zero. -/
theorem tendsto_omegaWidth_div_mean :
    Tendsto (fun j => (omegaWidth j : ℝ) / omegaMean j) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j => omegaMean j ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_omegaMean
  have hinv : Tendsto (fun j => (omegaMean j)⁻¹) atTop (𝓝 0) :=
    tendsto_omegaMean.inv_tendsto_atTop
  refine tendsto_const_nhds.squeeze' (by simpa only [add_zero] using hpow.add hinv)
    (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) (omegaMean_nonneg j)) ?_
  filter_upwards [tendsto_omegaMean.eventually (eventually_gt_atTop 0)] with j hj
  have hceil : (omegaWidth j : ℝ) ≤ (omegaMean j) ^ (3 / 4 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (omegaMean_nonneg j) _)).le
  calc
    (omegaWidth j : ℝ) / omegaMean j ≤ ((omegaMean j) ^ (3 / 4 : ℝ) + 1) / omegaMean j :=
      div_le_div_of_nonneg_right hceil hj.le
    _ = omegaMean j ^ (-(1 / 4) : ℝ) + (omegaMean j)⁻¹ := by
      rw [add_div, one_div, show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hj.ne']

/-- The variance factor divided by the squared width tends to zero. -/
theorem tendsto_omegaMean_div_width_sq :
    Tendsto (fun j => omegaMean j / (omegaWidth j : ℝ) ^ 2) atTop (𝓝 0) := by
  have hpow : Tendsto (fun j => omegaMean j ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_omegaMean
  refine tendsto_const_nhds.squeeze' hpow
    (Eventually.of_forall fun j => div_nonneg (omegaMean_nonneg j) (sq_nonneg _)) ?_
  filter_upwards [tendsto_omegaMean.eventually (eventually_gt_atTop 0)] with j hj
  have hceil : (omegaMean j) ^ (3 / 4 : ℝ) ≤ (omegaWidth j : ℝ) := Nat.le_ceil _
  have hpow_pos : 0 < omegaMean j ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hj _
  calc
    omegaMean j / (omegaWidth j : ℝ) ^ 2
      ≤ omegaMean j / ((omegaMean j) ^ (3 / 4 : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left hj.le (sq_pos_of_pos hpow_pos) (by gcongr)
    _ = omegaMean j ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le,
        show (-(1 / 2) : ℝ) = 1 - 3 / 4 * (2 : ℕ) by norm_num, Real.rpow_sub hj,
        Real.rpow_one]

/-- A block's small width, increased by one, is at most twice the block
length for every sufficiently large block. -/
theorem eventually_omegaWidth_add_one_le :
    ∀ᶠ j in atTop, omegaWidth j + 1 ≤ 2 ^ (j + 1) := by
  filter_upwards [tendsto_omegaMean.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2 : ℕ)] with j hj h₂
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hmean : omegaMean j ≤ ((j + 3 : ℕ) : ℝ) := by
    calc
      omegaMean j ≤ 1 + Real.log (omegaCutoff j : ℝ) :=
        primeReciprocalSum_le_one_add_log _
      _ = 1 + ((j + 2 : ℕ) : ℝ) * Real.log 2 := by
        simp [omegaCutoff, Real.log_pow]
      _ ≤ 1 + ((j + 2 : ℕ) : ℝ) * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _
      _ = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
  have hwidth : omegaWidth j ≤ j + 3 :=
    Nat.ceil_le.mpr ((Real.rpow_le_self_of_one_le hj (by norm_num)).trans hmean)
  have hpow := Nat.lt_two_pow_self (n := j)
  rw [pow_succ]
  omega

end Erdos122
