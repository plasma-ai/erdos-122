module

public import Erdos122.BigOmegaMoments
public import Erdos122.OmegaCounts
public import Erdos122.OmegaEstimates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exceptional widths for shifted prime-divisor counts

The variance bounds for both prime-factor counts give few deviant inputs
on each dyadic block. A double count bounds the starts that see too many
of them. Widening the windows at these starts gives a positive, growing
width with bounded normalized counts.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos122

private def dyadicBlock (j : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ j) (2 ^ (j + 1))

private theorem log2_mem_dyadicBlock {u : ℕ} (hu : 0 < u) :
    u ∈ dyadicBlock u.log2 :=
  Finset.mem_Ico.mpr ⟨(Nat.le_log2 hu.ne').mp le_rfl, Nat.lt_log2_self⟩

private theorem log2_eq_of_mem_dyadicBlock {u j : ℕ} (hu : u ∈ dyadicBlock j) :
    u.log2 = j := by
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hu
  have hu0 : u ≠ 0 := ne_of_gt ((pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hl)
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.log2_lt hu0).mpr hr))
    ((Nat.le_log2 hu0).mpr hl)

open scoped Classical in
/-- Eventual density-zero bounds on individual dyadic blocks imply density
zero on initial segments, including a possibly incomplete last block. -/
theorem densityZero_of_dyadic_counts {S : Set ℕ}
    (h : ∀ k : ℕ, ∀ᶠ j in atTop,
      k * ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (· ∈ S)).card ≤ 2 ^ j) :
    DensityZero S := by
  classical
  change ∀ k : ℕ, ∀ᶠ j in atTop, k * ((dyadicBlock j).filter (· ∈ S)).card ≤ 2 ^ j at h
  intro k
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h (4 * k))
  let P (n : ℕ) := ((Finset.range n).filter (· ∈ S)).card
  have hmono : Monotone P := fun _ _ hab =>
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hstep (j : ℕ) : P (2 ^ (j + 1)) ≤ P (2 ^ j) +
      ((dyadicBlock j).filter (· ∈ S)).card := by
    have he : Finset.range (2 ^ (j + 1)) = Finset.range (2 ^ j) ∪ dyadicBlock j := by
      ext u
      simp only [dyadicBlock, Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
      rw [pow_succ]
      omega
    simpa only [P, he, Finset.filter_union] using
      (Finset.card_union_le ((Finset.range (2 ^ j)).filter (· ∈ S))
        ((dyadicBlock j).filter (· ∈ S)))
  have hpref (j : ℕ) : 4 * k * P (2 ^ j) ≤ 4 * k * 2 ^ J + 2 ^ j := by
    induction j with
    | zero =>
      have hJpos : 1 ≤ (2 : ℕ) ^ J :=
        Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) J)
      have hp : P (2 ^ 0) ≤ 2 ^ J :=
        (hmono (by simpa only [pow_zero] using hJpos)).trans
          (Finset.card_filter_le .. |>.trans_eq (Finset.card_range _))
      exact (Nat.mul_le_mul_left _ hp).trans (Nat.le_add_right ..)
    | succ j ih =>
      by_cases hj : J ≤ j
      · have hs := Nat.mul_le_mul_left (4 * k) (hstep j)
        rw [Nat.mul_add] at hs
        have hb := hJ j hj
        simp only [pow_succ] at hs ⊢
        omega
      · have hp : P (2 ^ (j + 1)) ≤ 2 ^ J :=
          (hmono (Nat.pow_le_pow_right (by decide) (by omega))).trans
            (Finset.card_filter_le .. |>.trans_eq (Finset.card_range _))
        exact (Nat.mul_le_mul_left _ hp).trans (Nat.le_add_right ..)
  refine ⟨max 1 (2 * k * 2 ^ J), fun n hn => ?_⟩
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp (log2_mem_dyadicBlock
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)))
  have hlast := hpref (n.log2 + 1)
  have hle := Nat.mul_le_mul_left (4 * k) (hmono hr.le)
  have hprefix : 2 * k * 2 ^ J ≤ n := (le_max_right _ _).trans hn
  simp only [pow_succ, Nat.mul_assoc] at hlast hle
  rw [Nat.mul_assoc] at hprefix
  change k * P n ≤ n
  omega

private noncomputable def deviantInputs (g : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  shiftDeviations g (omegaCutoff j) (omegaMean j) (omegaWidth j)

private noncomputable def exceptionalStarts (g : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  exceptionalShiftStarts g (dyadicBlock j) (deviantInputs g j) (omegaWidth j)

private theorem eventually_deviant_count_le {g : ℕ → ℕ} {K : ℝ} (hK : 0 < K)
    (hvariance : ∀ j : ℕ, (∑ n ∈ Finset.Icc 1 (omegaCutoff j),
      ((g n : ℝ) - omegaMean j) ^ 2) ≤ K * (omegaCutoff j : ℝ) * (omegaMean j + 1))
    (k : ℕ) : ∀ᶠ j in atTop, k * (deviantInputs g j).card ≤ 2 ^ j := by
  classical
  have hε : 0 < (8 * K * (k + 1 : ℝ))⁻¹ := by positivity
  filter_upwards [(tendsto_order.1 tendsto_omegaMean_div_width_sq).2 _ hε,
    (tendsto_atTop.1 tendsto_omegaWidth) 1,
    (tendsto_atTop.1 tendsto_omegaMean) 1] with j hratio hwidth hmean
  have hH : 0 < (omegaWidth j : ℝ) := by exact_mod_cast (show 0 < omegaWidth j by omega)
  have hcheb : ((deviantInputs g j).card : ℝ) * (omegaWidth j : ℝ) ^ 2 ≤
      2 * K * (omegaCutoff j : ℝ) * omegaMean j := calc
    _ = ∑ _n ∈ deviantInputs g j, (omegaWidth j : ℝ) ^ 2 := by simp
    _ ≤ ∑ n ∈ deviantInputs g j, ((g n : ℝ) - omegaMean j) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hd : (omegaWidth j : ℝ) < |(g n : ℝ) - omegaMean j| :=
        (Finset.mem_filter.mp hn).2
      simpa only [sq_abs] using (pow_le_pow_left₀ hH.le hd.le 2)
    _ ≤ ∑ n ∈ Finset.Icc 1 (omegaCutoff j), ((g n : ℝ) - omegaMean j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ K * (omegaCutoff j : ℝ) * (omegaMean j + 1) := hvariance j
    _ ≤ _ := by
      calc
        _ ≤ K * (omegaCutoff j : ℝ) * (2 * omegaMean j) := by gcongr; linarith
        _ = _ := by ring
  have hcard : ((deviantInputs g j).card : ℝ) ≤
      2 * K * (omegaCutoff j : ℝ) * (omegaMean j / (omegaWidth j : ℝ) ^ 2) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr hcheb
  have hX : (omegaCutoff j : ℝ) = 4 * (2 : ℝ) ^ j := by
    simp only [omegaCutoff]
    push_cast
    rw [pow_add]
    ring
  have hr : 8 * K * (k + 1 : ℝ) * (omegaMean j / (omegaWidth j : ℝ) ^ 2) ≤ 1 := by
    rw [inv_eq_one_div] at hratio
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hratio.le
  have hkr : 8 * K * (k : ℝ) * (omegaMean j / (omegaWidth j : ℝ) ^ 2) ≤ 1 := by
    refine le_trans ?_ hr
    gcongr
    norm_num
  have hmul := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) k)
  rw [hX] at hmul
  exact_mod_cast (calc
    (k : ℝ) * ((deviantInputs g j).card : ℝ) ≤
        (2 : ℝ) ^ j * (8 * K * (k : ℝ) * (omegaMean j / (omegaWidth j : ℝ) ^ 2)) := by
      convert hmul using 1
      ring
    _ ≤ (2 : ℝ) ^ j := by
      simpa using mul_le_mul_of_nonneg_left hkr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j))

private def exceptionalLocations (g : ℕ → ℕ) : Set ℕ :=
  {u | u ∈ exceptionalStarts g u.log2 ∨ u ∈ deviantInputs g u.log2}

private theorem densityZero_exceptionalLocations {g : ℕ → ℕ}
    (h : ∀ k : ℕ, ∀ᶠ j in atTop, k * (deviantInputs g j).card ≤ 2 ^ j) :
    DensityZero (exceptionalLocations g) := by
  classical
  apply densityZero_of_dyadic_counts
  intro k
  filter_upwards [h (2 * k)] with j hj
  have hsub : (dyadicBlock j).filter (· ∈ exceptionalLocations g) ⊆
      exceptionalStarts g j ∪ deviantInputs g j := by
    intro u hu
    obtain ⟨hub, hue⟩ := Finset.mem_filter.mp hu
    simpa only [exceptionalLocations, Set.mem_ofPred_eq, log2_eq_of_mem_dyadicBlock hub,
      Finset.mem_union] using hue
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have he : (exceptionalStarts g j).card ≤ (deviantInputs g j).card :=
    exceptionalShiftStarts_card_le _ _ _ _
  have hsum : (exceptionalStarts g j).card + (deviantInputs g j).card ≤
      2 * (deviantInputs g j).card := by omega
  exact (Nat.mul_le_mul_left k (hcard.trans hsum)).trans (by
    simpa only [Nat.mul_left_comm k 2, ← Nat.mul_assoc] using hj)

private theorem eventually_at_log2 {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) :
    ∀ᶠ u in atTop, 0 < u ∧ P u.log2 := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2 ^ j, fun u hu => ?_⟩
  have hu0 : 0 < u := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hu
  exact ⟨hu0, hj _ ((Nat.le_log2 hu0.ne').mpr hu)⟩

private noncomputable def integerWidth (g : ℕ → ℕ) (u : ℕ) : ℕ := by
  classical
  exact if u ∈ exceptionalStarts g u.log2 then
    max (max 1 (omegaWidth u.log2)) (2 * (u + 1)) else max 1 (omegaWidth u.log2)

private theorem integerWidth_lower (g : ℕ → ℕ) (u : ℕ) :
    max 1 (omegaWidth u.log2) ≤ integerWidth g u := by
  classical
  unfold integerWidth
  split_ifs
  · exact le_max_left ..
  · exact le_rfl

private theorem integerShift_admissible_bounded {g : ℕ → ℕ} {K : ℝ} (hK : 0 < K)
    (hvariance : ∀ j : ℕ, (∑ n ∈ Finset.Icc 1 (omegaCutoff j),
      ((g n : ℝ) - omegaMean j) ^ 2) ≤ K * (omegaCutoff j : ℝ) * (omegaMean j + 1)) :
    ∃ F : ℝ → ℝ, Admissible (fun n : ℕ => (g n : ℝ)) F ∧
      ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
        (hits (fun n : ℕ => (g n : ℝ)) x (F x) : ℝ) ≤ 7 * F x := by
  classical
  let F (x : ℝ) : ℝ := integerWidth g ⌊x⌋₊
  refine ⟨F, ⟨?_, ?_, exceptionalLocations g,
    densityZero_exceptionalLocations (eventually_deviant_count_le hK hvariance), ?_⟩, ?_⟩
  · intro x _
    change (0 : ℝ) < (integerWidth g ⌊x⌋₊ : ℝ)
    exact_mod_cast (Nat.zero_lt_one.trans_le
      ((le_max_left _ _).trans (integerWidth_lower g ⌊x⌋₊)))
  · intro L
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_at_log2 ((tendsto_atTop.1 tendsto_omegaWidth) L))
    refine ⟨N, fun x hx => ?_⟩
    change (L : ℝ) ≤ (integerWidth g ⌊x⌋₊ : ℝ)
    exact_mod_cast (hN _ (Nat.le_floor hx)).2.trans
      ((le_max_right _ _).trans (integerWidth_lower g ⌊x⌋₊))
  · intro m
    have hε : 0 < (1 : ℝ) / (m + 1) := by positivity
    have hratio := (tendsto_order.1 tendsto_omegaWidth_div_mean).2 _ hε
    have hmean : ∀ᶠ j in atTop, 0 < omegaMean j :=
      ((tendsto_atTop.1 tendsto_omegaMean) 1).mono (fun _ hj => zero_lt_one.trans_le hj)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_at_log2
      (hratio.and (hmean.and ((tendsto_atTop.1 tendsto_omegaWidth) 1))))
    refine ⟨N, fun u hu hout => ?_⟩
    obtain ⟨hu0, hr, ha, hh⟩ := hN u hu
    have he : u ∉ exceptionalStarts g u.log2 := fun h => hout (Or.inl h)
    have hd : u ∉ deviantInputs g u.log2 := fun h => hout (Or.inr h)
    have hub := (Finset.mem_Ico.mp (log2_mem_dyadicBlock hu0)).2
    have hX : u ≤ omegaCutoff u.log2 := hub.le.trans (by simp [omegaCutoff, pow_succ])
    have hdev : |(g u : ℝ) - omegaMean u.log2| ≤ omegaWidth u.log2 := by
      apply le_of_not_gt
      intro h
      exact hd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu0, hX⟩, h⟩)
    have hprod : (omegaWidth u.log2 : ℝ) * (m + 1) < omegaMean u.log2 := by
      have hh' := (div_lt_iff₀ ha).mp hr
      rw [div_mul_eq_mul_div, one_mul] at hh'
      exact (lt_div_iff₀ (by positivity)).mp hh'
    have hF : F u = omegaWidth u.log2 := by
      simp [F, integerWidth, he, hh]
    rw [hF]
    linarith [(abs_le.mp hdev).1]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_at_log2
      (((tendsto_atTop.1 tendsto_omegaWidth) 1).and eventually_omegaWidth_add_one_le))
    refine ⟨N, fun x hx => ?_⟩
    let u := ⌊x⌋₊
    let w := integerWidth g u
    obtain ⟨hu0, hH, hupper⟩ := hN u (Nat.le_floor hx)
    have hx0 : 0 ≤ x := (Nat.cast_nonneg N).trans hx
    have hmono := hits_mono_interval (f := fun n : ℕ => (g n : ℝ))
      (h := (w : ℝ)) (k := (w : ℝ) + 1) (Nat.floor_le hx0 : (u : ℝ) ≤ x)
      (by linarith [Nat.lt_floor_add_one x])
    change (hits (fun n : ℕ => (g n : ℝ)) x (w : ℝ) : ℝ) ≤ 7 * (w : ℝ)
    by_cases he : u ∈ exceptionalStarts g u.log2
    · have hw : u + 1 ≤ w := by
        exact (by omega : u + 1 ≤ 2 * (u + 1)).trans (by simp [w, integerWidth, he])
      have h := hmono.trans (by
        simpa only [Nat.cast_add, Nat.cast_one] using
          hits_int_le (fun n : ℕ => (g n : ℝ)) u (w + 1))
      exact_mod_cast h.trans (by omega : u + (w + 1) ≤ 7 * w)
    · have hub := log2_mem_dyadicBlock hu0
      have hright := (Finset.mem_Ico.mp hub).2
      have hX : u + omegaWidth u.log2 + 1 ≤ omegaCutoff u.log2 := by
        rw [omegaCutoff, show u.log2 + 2 = (u.log2 + 1) + 1 by rfl, pow_succ]
        omega
      have hw : w = omegaWidth u.log2 := by simp [w, integerWidth, he, max_eq_right hH]
      rw [hw] at hmono ⊢
      exact_mod_cast hmono.trans (shift_hits_le he hub hH hX)

/-- A positive, growing width is small relative to `ω` on a single set of
natural density one and gives at most seven hits per unit of width on a real tail. -/
theorem omega_admissible_bounded :
    ∃ F : ℝ → ℝ, Admissible (fun n : ℕ => (n.primeFactors.card : ℝ)) F ∧
      ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
        (hits (fun n : ℕ => (n.primeFactors.card : ℝ)) x (F x) : ℝ) ≤ 7 * F x :=
  integerShift_admissible_bounded (K := 3) (by norm_num) fun j =>
    (omega_variance (omegaCutoff j)).trans (by
      change 3 * (omegaCutoff j : ℝ) * omegaMean j ≤ _
      gcongr
      exact le_add_of_nonneg_right zero_le_one)

/-- The exceptional-width construction also bounds the hit count for `Ω`,
which counts prime factors with multiplicity. -/
theorem bigOmega_admissible_bounded :
    ∃ F : ℝ → ℝ, Admissible (fun n : ℕ => (ArithmeticFunction.cardFactors n : ℝ)) F ∧
      ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x →
        (hits (fun n : ℕ => (ArithmeticFunction.cardFactors n : ℝ)) x (F x) : ℝ) ≤ 7 * F x := by
  obtain ⟨K, hK, hvariance⟩ := bigOmega_variance
  exact integerShift_admissible_bounded hK fun j => hvariance (omegaCutoff j)

end Erdos122
