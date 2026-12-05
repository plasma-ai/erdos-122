module

public import Erdos122.Omega
public import Erdos122.Tau.Mertens
public import Erdos122.Tau.PowerfulPart
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dyadic estimates for shifted divisor counts

Mertens' estimate recenters the elementary variance of `ω` at `log log X`.
At ordinary starts the resulting lower bound on `τ` makes the test width
admissible for any fixed obstruction parameters. Integrality transfers a
real-start overload estimate to the integer block. The dyadic summation in
`Omega` then gives natural density zero for the obstruction set.
-/

@[expose] public section

namespace Erdos122.Tau

open Filter Finset MeasureTheory
open scoped ENNReal Topology

private theorem tendsto_log_natCast : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_log_nat :
    Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast

private theorem eventually_primeReciprocalSum_mul_close
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ D : ℝ, ∀ᶠ X : ℕ in atTop,
      |primeReciprocalSum (c * X) - Real.log (Real.log (X : ℝ))| ≤ D := by
  obtain ⟨C, _, hbound⟩ := exists_primeReciprocalSum_sub_log_log_le
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc'
  refine ⟨C + Real.log (c : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_log_natCast.eventually_ge_atTop 1]
    with X hX hlogX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hlog_mul : Real.log ((c * X : ℕ) : ℝ) = Real.log (c : ℝ) + Real.log (X : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hcpos.ne' hXpos.ne']
  have hlog_le : Real.log ((c * X : ℕ) : ℝ) ≤ (c : ℝ) * Real.log (X : ℝ) := by
    rw [hlog_mul]
    have h := Real.log_le_sub_one_of_pos hcpos
    nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hlogX)]
  have hlog_log_lower : Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log ((c * X : ℕ) : ℝ)) :=
    Real.log_le_log hlogXpos (by rw [hlog_mul]; linarith)
  have hlog_log_upper : Real.log (Real.log ((c * X : ℕ) : ℝ)) ≤
      Real.log (c : ℝ) + Real.log (Real.log (X : ℝ)) := by
    rw [← Real.log_mul hcpos.ne' hlogXpos.ne']
    exact Real.log_le_log (by rw [hlog_mul]; linarith) hlog_le
  have hcX : 2 ≤ c * X := hX.trans (by simpa using Nat.mul_le_mul_right X hc)
  calc
    _ ≤ |primeReciprocalSum (c * X) - Real.log (Real.log ((c * X : ℕ) : ℝ))| +
        |Real.log (Real.log ((c * X : ℕ) : ℝ)) - Real.log (Real.log (X : ℝ))| :=
      abs_sub_le _ _ _
    _ ≤ C + Real.log (c : ℝ) := by
      refine add_le_add (hbound (c * X) hcX) ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hlog_log_lower)]
      linarith

private theorem omega_variance_of_close_center (N : ℕ) {ell D : ℝ}
    (hcenter : |primeReciprocalSum N - ell| ≤ D) :
    ∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℝ) - ell) ^ 2 ≤
      (N : ℝ) * (6 * ell + (6 * D + 2 * D ^ 2)) := by
  have hmean := (le_abs_self (primeReciprocalSum N - ell)).trans hcenter
  have hcenter_sq : (primeReciprocalSum N - ell) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs (primeReciprocalSum N - ell)]
    exact pow_le_pow_left₀ (abs_nonneg _) hcenter 2
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (2 * ((n.primeFactors.card : ℝ) - primeReciprocalSum N) ^ 2
        + 2 * D ^ 2) := by
      refine sum_le_sum fun n _ => ?_
      nlinarith [sq_nonneg ((n.primeFactors.card : ℝ) - 2 * primeReciprocalSum N + ell)]
    _ = 2 * (∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℝ) - primeReciprocalSum N) ^ 2) +
        (N : ℝ) * (2 * D ^ 2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ _ := by
      have hvar := omega_variance N
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (show 0 ≤ ell + D - primeReciprocalSum N by linarith)]

/-- At any fixed multiple of the block base, the number of inputs outside the
band of radius `(log log X) ^ (3 / 4)`, divided by `X`, tends to zero. -/
theorem tendsto_omegaBandExceptions_prefix {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun X : ℕ => (((Icc 1 (c * X)).filter fun n =>
      (Real.log (Real.log (X : ℝ))) ^ (3 / 4 : ℝ) <
        |(n.primeFactors.card : ℝ) - Real.log (Real.log (X : ℝ))|).card : ℝ) / X)
      atTop (𝓝 0) := by
  classical
  obtain ⟨D, hmean⟩ := eventually_primeReciprocalSum_mul_close hc
  let ell := fun X : ℕ => Real.log (Real.log (X : ℝ))
  let B := 6 * D + 2 * D ^ 2
  have hhalf : Tendsto (fun X => ell X ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_log_log_nat
  have hthreehalves : Tendsto (fun X => ell X ^ (-(3 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_log_log_nat
  have hupper : Tendsto (fun X => (c : ℝ) *
      (6 * ell X ^ (-(1 / 2) : ℝ) + B * ell X ^ (-(3 / 2) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      Tendsto.const_mul (c : ℝ) ((hhalf.const_mul 6).add (hthreehalves.const_mul B))
  refine tendsto_const_nhds.squeeze' hupper
    (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg X)) ?_
  filter_upwards [hmean, tendsto_log_log_nat.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with X hX hell hXpos
  let bad := (Icc 1 (c * X)).filter fun n =>
    ell X ^ (3 / 4 : ℝ) < |(n.primeFactors.card : ℝ) - ell X|
  let r := ell X ^ (3 / 4 : ℝ)
  change 0 < ell X at hell
  have hr : 0 < r := Real.rpow_pos_of_pos hell _
  have hcount : (bad.card : ℝ) * r ^ 2 ≤ (c * X : ℕ) * (6 * ell X + B) := by
    calc
      _ = ∑ n ∈ bad, r ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, ((n.primeFactors.card : ℝ) - ell X) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have hn' : r < |(n.primeFactors.card : ℝ) - ell X| := (mem_filter.mp hn).2
        rw [← sq_abs ((n.primeFactors.card : ℝ) - ell X)]
        gcongr
      _ ≤ ∑ n ∈ Icc 1 (c * X), ((n.primeFactors.card : ℝ) - ell X) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ _ := omega_variance_of_close_center _ hX
  have hXreal : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hpow : r ^ 2 = ell X ^ (3 / 2 : ℝ) := by
    rw [show r = ell X ^ (3 / 4 : ℝ) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hell.le]
    norm_num
  change (bad.card : ℝ) / X ≤ _
  calc
    _ = (bad.card : ℝ) * r ^ 2 / (X * r ^ 2) := by
      rw [mul_div_mul_right _ _ (sq_pos_of_pos hr).ne']
    _ ≤ (c * X : ℕ) * (6 * ell X + B) / (X * r ^ 2) :=
      div_le_div_of_nonneg_right hcount (mul_nonneg hXreal.le (sq_nonneg _))
    _ = (c : ℝ) * ((6 * ell X + B) / r ^ 2) := by
      rw [Nat.cast_mul]
      field_simp
    _ = _ := by
      have hfirst : ell X / ell X ^ (3 / 2 : ℝ) = ell X ^ (-(1 / 2) : ℝ) := by
        rw [show (-(1 / 2) : ℝ) = 1 - 3 / 2 by norm_num, Real.rpow_sub hell, Real.rpow_one]
      have hsecond : (ell X ^ (3 / 2 : ℝ))⁻¹ = ell X ^ (-(3 / 2) : ℝ) := by
        rw [Real.rpow_neg hell.le]
      rw [hpow, add_div, mul_div_assoc, div_eq_mul_inv B, hfirst, hsecond]

/-- The same band excludes a vanishing fraction of the integers in `[X, 2X]`. -/
theorem tendsto_omegaBandExceptions_dyadic :
    Tendsto (fun X : ℕ => (((Icc X (2 * X)).filter fun n =>
      (Real.log (Real.log (X : ℝ))) ^ (3 / 4 : ℝ) <
        |(n.primeFactors.card : ℝ) - Real.log (Real.log (X : ℝ))|).card : ℝ) / X)
      atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (tendsto_omegaBandExceptions_prefix
    (show 1 ≤ (2 : ℕ) by decide))
    (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg X)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg X)
  intro n hn
  obtain ⟨hnI, hnB⟩ := mem_filter.mp hn
  obtain ⟨hnL, hnU⟩ := mem_Icc.mp hnI
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hX.trans hnL, hnU⟩, hnB⟩

/-- The fraction of starts in `[X, 2X]` below three quarters of `log log X` tends to zero. -/
theorem tendsto_omegaLowerExceptions_dyadic :
    Tendsto (fun X : ℕ => (((Icc X (2 * X)).filter fun n =>
      (n.primeFactors.card : ℝ) < (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ))).card : ℝ) / X)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) ^ (-(1 / 4) : ℝ))
      atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_log_log_nat
  refine tendsto_const_nhds.squeeze' tendsto_omegaBandExceptions_dyadic
    (Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg X)) ?_
  filter_upwards [tendsto_log_log_nat.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with X hpos hrX
  let ell := Real.log (Real.log (X : ℝ))
  have hband : ell ^ (3 / 4 : ℝ) ≤ ell / 4 := by
    change ell ^ (-(1 / 4) : ℝ) < 1 / 4 at hrX
    rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hpos.ne'] at hrX
    have h := (div_lt_iff₀ hpos).mp hrX
    linarith
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg X)
  intro n hn
  obtain ⟨hnI, hnL⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnI, ?_⟩
  change ell ^ (3 / 4 : ℝ) < |(n.primeFactors.card : ℝ) - ell|
  rw [abs_sub_comm]
  refine hband.trans_lt ((show ell / 4 < ell - (n.primeFactors.card : ℝ) by
    change (n.primeFactors.card : ℝ) < (3 / 4 : ℝ) * ell at hnL
    linarith).trans_le (le_abs_self _))

/-- An integer form of the lower-tail estimate, for dyadic density arguments. -/
theorem eventually_mul_card_omegaLowerExceptions_le (k : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      k * ((Ico X (2 * X)).filter fun n =>
        (n.primeFactors.card : ℝ) < (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ))).card ≤ X := by
  by_cases hk : k = 0
  · simp [hk]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  filter_upwards [tendsto_omegaLowerExceptions_dyadic.eventually
    (eventually_lt_nhds (inv_pos.mpr hkpos)), eventually_gt_atTop (0 : ℕ)] with X hX hXpos
  have hXreal : (0 : ℝ) < X := by exact_mod_cast hXpos
  have h := (div_lt_iff₀ hXreal).mp hX
  have h' := mul_lt_mul_of_pos_left h hkpos
  rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul] at h'
  apply le_trans (Nat.mul_le_mul_left k (card_le_card (filter_subset_filter _ Ico_subset_Icc_self)))
  exact_mod_cast h'.le

/-- The test width at block scale `X` is the integer part of `(log X)^(1/4)`. -/
noncomputable def tauWidth (X : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊

/-- Real starts in `[X, 2X)` whose open window has more than `C` hits per unit of width. -/
def tauOverloadStarts (C X : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ico (X : ℝ) (2 * (X : ℝ)) ∧ C * tauWidth X < hits tau x (tauWidth X)}

/-- The same overload test on integer starts. -/
noncomputable def tauIntegerOverloadStarts (C X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico X (2 * X)).filter fun u => C * tauWidth X < hits tau u (tauWidth X)

theorem tendsto_tauWidth : Tendsto tauWidth atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_log_natCast)

/-- Eventually the right endpoint of any test window in the block is at most `3X`. -/
theorem eventually_tauWidth_le : ∀ᶠ X : ℕ in atTop, tauWidth X ≤ X := by
  filter_upwards [tendsto_log_natCast.eventually_ge_atTop 1] with X hlog
  apply Nat.floor_le_of_le
  exact (Real.rpow_le_self_of_one_le hlog (by norm_num)).trans (Real.log_le_self (Nat.cast_nonneg X))

/-- On the ordinary lower-tail complement, the test width is small relative to `τ`. -/
theorem eventually_mul_tauWidth_le_tau (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ u : ℕ, 0 < u →
      (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (u.primeFactors.card : ℝ) →
      (m : ℝ) * (tauWidth X : ℝ) ≤ tau u := by
  let β : ℝ := (3 / 4 : ℝ) * Real.log 2
  have hβ : 0 < β - 1 / 4 := by
    dsimp [β]
    linarith [Real.log_two_gt_d9]
  have hdecay : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (-(β - 1 / 4)))
      atTop (𝓝 0) := (tendsto_rpow_neg_atTop hβ).comp tendsto_log_natCast
  have hm : 0 < (1 : ℝ) / (m + 1) := by positivity
  filter_upwards [(tendsto_order.1 hdecay).2 _ hm,
    tendsto_log_natCast.eventually_ge_atTop 1] with X hdecayX hlog
  intro u hu homega
  have hlog_pos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hlog
  have hwidth : (tauWidth X : ℝ) ≤ Real.log (X : ℝ) ^ (1 / 4 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hlog_pos.le _)
  have hratio : Real.log (X : ℝ) ^ (1 / 4 : ℝ) / Real.log (X : ℝ) ^ β <
      1 / ((m : ℝ) + 1) := by
    rw [← Real.rpow_sub hlog_pos]
    rwa [show (1 / 4 : ℝ) - β = -(β - 1 / 4) by ring]
  have hpow_pos : 0 < Real.log (X : ℝ) ^ β := Real.rpow_pos_of_pos hlog_pos _
  have hprod : (m : ℝ) * Real.log (X : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.log (X : ℝ) ^ β := by
    have h := (div_lt_div_iff₀ hpow_pos (by positivity)).mp hratio
    linarith [Real.rpow_nonneg hlog_pos.le (1 / 4 : ℝ)]
  refine (mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg _)).trans (hprod.trans ?_)
  refine le_trans ?_ (two_pow_omega_le_tau hu)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos, Real.rpow_def_of_pos
    (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  calc
    _ = Real.log 2 * ((3 / 4 : ℝ) * Real.log (Real.log (X : ℝ))) := by dsimp [β]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left homega (Real.log_nonneg (by norm_num))

/-- A hit in an open window with integer start and width remains a hit when the
start moves less than one unit to the right, for any natural-valued shift. -/
theorem hits_int_le_hits_real (g : ℕ → ℕ) {u w : ℕ} {x : ℝ}
    (hu : (u : ℝ) ≤ x) (hx : x < (u : ℝ) + 1) :
    hits (fun n => (g n : ℝ)) u w ≤ hits (fun n => (g n : ℝ)) x w := by
  classical
  apply Finset.card_le_card
  intro n hn
  have hf (i : ℕ) (_ : 0 < i) : 0 ≤ (g i : ℝ) := Nat.cast_nonneg _
  obtain ⟨hn, hleft, hright⟩ := (mem_hit_indices_iff hf _ _ _).mp hn
  have hnat : u < n + g n := by exact_mod_cast hleft
  have hnext : (u : ℝ) + 1 ≤ (n : ℝ) + (g n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hnat)
  exact (mem_hit_indices_iff hf _ _ _).mpr
    ⟨hn, hx.trans_le hnext, hright.trans_le (add_le_add_left hu _)⟩

/-- The integer overload count is at most the measure of real overloads in the block. -/
theorem card_tauIntegerOverloadStarts_le_volume (C X : ℕ) :
    ((tauIntegerOverloadStarts C X).card : ℝ) ≤ (volume (tauOverloadStarts C X)).toReal := by
  classical
  let s := tauIntegerOverloadStarts C X
  let I (u : ℕ) : Set ℝ := Set.Ioo (u : ℝ) ((u : ℝ) + 1)
  have hdisj : Set.PairwiseDisjoint (↑s : Set ℕ) I := by
    intro u _ v _ huv
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    have hdist : ∀ {i j : ℕ}, i < j → (i : ℝ) + 1 ≤ (j : ℝ) := by
      intro i j hij
      exact_mod_cast Nat.succ_le_of_lt hij
    rcases lt_or_gt_of_ne huv with h | h
    · exact (not_lt_of_ge ((hdist h).trans hxv.1.le)) hxu.2
    · exact (not_lt_of_ge ((hdist h).trans hxu.1.le)) hxv.2
  have hvol : volume (⋃ u ∈ s, I u) = (s.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
    simp [I, Real.volume_Ioo]
  have hsub : (⋃ u ∈ s, I u) ⊆ tauOverloadStarts C X := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    obtain ⟨hub, hover⟩ := Finset.mem_filter.mp hu
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hub
    have hupper : (u : ℝ) + 1 ≤ 2 * (X : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hr
    have hmono : hits tau u (tauWidth X) ≤ hits tau x (tauWidth X) :=
      hits_int_le_hits_real (fun n => n.divisors.card) hxu.1.le hxu.2
    exact ⟨⟨(Nat.cast_le.mpr hl).trans hxu.1.le, hxu.2.trans_le hupper⟩, hover.trans_le hmono⟩
  have hblock : tauOverloadStarts C X ⊆ Set.Ico (X : ℝ) (2 * (X : ℝ)) := fun _ hx => hx.1
  have hfinite : volume (tauOverloadStarts C X) ≠ ∞ :=
    ne_of_lt ((measure_mono hblock).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
  simpa [hvol, s] using ENNReal.toReal_mono hfinite (measure_mono hsub)

/-- A vanishing measure of overloaded real starts on dyadic blocks gives the
corresponding vanishing proportion of overloaded integer starts. -/
theorem eventually_mul_card_tauIntegerOverloadStarts_le {C : ℕ}
    (h : Tendsto (fun j : ℕ => (volume (tauOverloadStarts C (2 ^ j))).toReal /
      (2 : ℝ) ^ j) atTop (𝓝 0)) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, k * (tauIntegerOverloadStarts C (2 ^ j)).card ≤ 2 ^ j := by
  have hk : 0 < (1 : ℝ) / (k + 1) := by positivity
  filter_upwards [(tendsto_order.1 h).2 _ hk] with j hj
  have hpos : 0 < (2 : ℝ) ^ j := by positivity
  have h := (div_lt_div_iff₀ hpos (by positivity)).mp hj
  have hcard := card_tauIntegerOverloadStarts_le_volume C (2 ^ j)
  have hmul := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (k : ℝ) + 1 by positivity)
  have hbound : (k : ℝ) * ((tauIntegerOverloadStarts C (2 ^ j)).card : ℝ) ≤ (2 : ℝ) ^ j :=
    calc
      _ ≤ ((k : ℝ) + 1) * ((tauIntegerOverloadStarts C (2 ^ j)).card : ℝ) := by
        gcongr
        norm_num
      _ ≤ _ := by linarith
  exact_mod_cast hbound

/-- An `o(X)` bound for overloaded integer starts in each dyadic block forces
natural density zero for every fixed pair of obstruction parameters. -/
theorem densityZero_tau_obstructions_of_dyadic_overload {C : ℕ}
    (h : ∀ k : ℕ, ∀ᶠ j : ℕ in atTop,
      k * (tauIntegerOverloadStarts C (2 ^ j)).card ≤ 2 ^ j) (L m : ℕ) :
    DensityZero (obstructions tau C L m) := by
  classical
  apply densityZero_of_dyadic_counts
  intro k
  have hbase : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h (2 * k), hbase.eventually (eventually_mul_card_omegaLowerExceptions_le (2 * k)),
    (tendsto_tauWidth.comp hbase).eventually_ge_atTop L,
    hbase.eventually (eventually_mul_tauWidth_le_tau m)] with j hover hlow hL hsmall
  let X : ℕ := 2 ^ j
  let bad : Finset ℕ := (Finset.Ico X (2 * X)).filter
    (fun u => (u.primeFactors.card : ℝ) < (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ)))
  have hblock : 2 ^ (j + 1) = 2 * X := by rw [pow_succ, mul_comm]
  have hsub : (Finset.Ico X (2 * X)).filter (· ∈ obstructions tau C L m) ⊆
      tauIntegerOverloadStarts C X ∪ bad := by
    intro u hu
    obtain ⟨hub, hobs⟩ := Finset.mem_filter.mp hu
    by_cases hdev : (u.primeFactors.card : ℝ) <
        (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hub, hdev⟩)
    · have hu0 : 0 < u := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le
        (Finset.mem_Ico.mp hub).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hub, hobs (tauWidth X) hL (hsmall u hu0 (le_of_not_gt hdev))⟩)
  rw [hblock]
  change k * ((Finset.Ico X (2 * X)).filter (· ∈ obstructions tau C L m)).card ≤ X
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hscaled := Nat.mul_le_mul_left k hcard
  rw [Nat.mul_add] at hscaled
  change 2 * k * bad.card ≤ X at hlow
  change 2 * k * (tauIntegerOverloadStarts C X).card ≤ X at hover
  rw [Nat.mul_assoc] at hlow hover
  omega

end Erdos122.Tau
