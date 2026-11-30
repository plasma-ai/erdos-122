module

public import Erdos122.Tau.Reduction
public import Erdos122.Tau.WindowPhaseBasic
import Erdos122.OmegaCounts

/-!
# From a short phase comparison to the divisor-function window estimate

A hit for a real start also lies in the right-closed window at its
integer floor. In these integer windows the bounded powerful parts give
translated windows for the squarefree cofactors. The phase comparison
bounds their Fourier majorants, while double counting controls the
discarded inputs.
-/

@[expose] public section

namespace Erdos122.Tau

open Finset Filter MeasureTheory
open scoped Topology BigOperators

private def tauShift (n : ℕ) : ℕ := n.divisors.card

private noncomputable def tauHitIndices (X u : ℕ) : Finset ℕ :=
  (Icc 1 (3 * X)).filter (shiftWindow tauShift (tauWidth X) u)

private noncomputable def integerOverloads (C X : ℕ) : Finset ℕ :=
  (Ico X (2 * X)).filter fun u => C * tauWidth X < (tauHitIndices X u).card

private theorem volume_tauOverloadStarts_le {C X : ℕ} (hwX : tauWidth X ≤ X) :
    (volume (tauOverloadStarts C X)).toReal ≤ ((integerOverloads C X).card : ℝ) := by
  classical
  let E := integerOverloads C X
  let unit (u : ℕ) : Set ℝ := Set.Ico (u : ℝ) ((u : ℝ) + 1)
  have hdisj : Set.PairwiseDisjoint (↑E : Set ℕ) unit := by
    intro u _ v _ huv
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    have hdist : ∀ {i j : ℕ}, i < j → (i : ℝ) + 1 ≤ (j : ℝ) := by
      intro i j hij
      exact_mod_cast Nat.succ_le_of_lt hij
    rcases lt_or_gt_of_ne huv with h | h
    · exact (not_lt_of_ge ((hdist h).trans hxv.1)) hxu.2
    · exact (not_lt_of_ge ((hdist h).trans hxu.1)) hxv.2
  have hvol : volume (⋃ u ∈ E, unit u) = (E.card : ENNReal) := by
    rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
    simp [unit, Real.volume_Ico]
  have hsub : tauOverloadStarts C X ⊆ ⋃ u ∈ E, unit u := by
    intro x hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg X).trans hx.1.1
    let u := ⌊x⌋₊
    have hu : (u : ℝ) ≤ x := Nat.floor_le hx0
    have hxu : x < (u : ℝ) + 1 := Nat.lt_floor_add_one x
    have hblock : u ∈ Ico X (2 * X) := by
      refine mem_Ico.mpr ⟨(Nat.le_floor_iff hx0).mpr hx.1.1, (Nat.floor_lt hx0).mpr ?_⟩
      exact_mod_cast hx.1.2
    have hX : u < 2 * X := (mem_Ico.mp hblock).2
    have hhit : hits tau x (tauWidth X) ≤ (tauHitIndices X u).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hn0, hnlo, hnhi⟩ := (mem_hit_indices_iff (f := tau)
        (fun n _ => Nat.cast_nonneg (α := ℝ) n.divisors.card) _ _ _).mp hn
      have hlo : u < n + tauShift n := by
        change u < n + n.divisors.card
        dsimp only [tau] at hnlo
        exact_mod_cast (hu.trans_lt hnlo)
      have hhi : n + tauShift n < u + tauWidth X + 1 := by
        have h' : (n : ℝ) + tau n < (u : ℝ) + (tauWidth X : ℝ) + 1 := by
          linarith
        change n + n.divisors.card < u + tauWidth X + 1
        dsimp only [tau] at h'
        exact_mod_cast h'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0, by omega⟩, ?_⟩
      exact ⟨hlo, hhi⟩
    have hE : u ∈ E := mem_filter.mpr ⟨hblock, hx.2.trans_le hhit⟩
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hE, hu, hxu⟩⟩
  simpa [hvol, E] using ENNReal.toReal_mono
    (show volume (⋃ u ∈ E, unit u) ≠ ⊤ by rw [hvol]; simp) (measure_mono hsub)

/-! ## Retaining a band of prime-factor levels and a finite set of powerful parts -/

private noncomputable def omegaCenter (X : ℕ) : ℝ := Real.log (Real.log (X : ℝ))

private noncomputable def omegaRadius (X : ℕ) : ℝ := omegaCenter X ^ (3 / 4 : ℝ)

private noncomputable def omegaBand (X : ℕ) : Finset ℕ :=
  Ico ⌊omegaCenter X - omegaRadius X⌋₊ (⌊omegaCenter X + omegaRadius X⌋₊ + 1)

private theorem mem_omegaBand_of_abs_le {X k : ℕ}
    (h : |(k : ℝ) - omegaCenter X| ≤ omegaRadius X) : k ∈ omegaBand X := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  refine mem_Ico.mpr ⟨Nat.floor_le_of_le (by linarith), ?_⟩
  exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))

private theorem omegaBand_card_le {X : ℕ} (hX : 1 ≤ omegaCenter X) :
    ((omegaBand X).card : ℝ) ≤ 2 * omegaRadius X + 2 := by
  have hr : 0 ≤ omegaRadius X := Real.rpow_nonneg (by linarith) _
  have hcenter : omegaRadius X ≤ omegaCenter X :=
    Real.rpow_le_self_of_one_le hX (by norm_num)
  let lo := omegaCenter X - omegaRadius X
  let hi := omegaCenter X + omegaRadius X
  have hinterval : ⌊lo⌋₊ ≤ ⌊hi⌋₊ + 1 := by
    have hfloor := Nat.floor_le_floor (show lo ≤ hi by dsimp [lo, hi]; linarith)
    omega
  change ((Ico ⌊lo⌋₊ (⌊hi⌋₊ + 1)).card : ℝ) ≤ _
  rw [Nat.card_Ico, Nat.cast_sub hinterval, Nat.cast_add, Nat.cast_one]
  have hflo := Nat.lt_floor_add_one lo
  have hfhi : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by dsimp [hi]; linarith)
  dsimp [lo, hi] at hflo hfhi
  linarith

private theorem omegaBand_le {X k : ℕ} (hX : 1 ≤ omegaCenter X)
    (hk : k ∈ omegaBand X) : (k : ℝ) ≤ 2 * omegaCenter X := by
  have hr : 0 ≤ omegaRadius X := Real.rpow_nonneg (by linarith) _
  have hrle : omegaRadius X ≤ omegaCenter X :=
    Real.rpow_le_self_of_one_le hX (by norm_num)
  have hk' : k ≤ ⌊omegaCenter X + omegaRadius X⌋₊ :=
    Nat.le_of_lt_succ (mem_Ico.mp hk).2
  have hfloor : (⌊omegaCenter X + omegaRadius X⌋₊ : ℝ) ≤ omegaCenter X + omegaRadius X :=
    Nat.floor_le (by linarith)
  exact ((Nat.cast_le.mpr hk').trans hfloor).trans (by linarith)

private noncomputable def smallPowerful (A : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 A).filter Powerful

private theorem powerfulPart_dvd {n : ℕ} (hn : 0 < n) : powerfulPart n ∣ n :=
  ⟨squarefreePart n, (powerfulPart_mul_squarefreePart hn).symm⟩

private noncomputable def largePowerfulInputs (A X : ℕ) : Finset ℕ :=
  (Icc 1 (3 * X)).filter fun n => A < powerfulPart n

private noncomputable def offBandInputs (A X : ℕ) : Finset ℕ :=
  (Icc 1 (3 * X)).filter fun n =>
    powerfulPart n ∈ smallPowerful A ∧ (squarefreePart n).primeFactors.card ∉ omegaBand X

private noncomputable def discardedInputs (A X : ℕ) : Finset ℕ :=
  largePowerfulInputs A X ∪ offBandInputs A X

private theorem powerfulReciprocal_nonneg (a : ℕ) : 0 ≤ powerfulReciprocal a := by
  by_cases ha : Powerful a <;> simp [powerfulReciprocal, ha]

private theorem powerfulReciprocal_eq {a : ℕ} (ha : Powerful a) :
    powerfulReciprocal a = 1 / (a : ℝ) := by
  simp [powerfulReciprocal, ha]

private theorem largePowerfulInputs_card_le {A X : ℕ} (hX : 0 < X) :
    ((largePowerfulInputs A X).card : ℝ) / X ≤
      3 * ∑' i : ℕ, powerfulReciprocal (i + (A + 1)) := by
  classical
  let P := (Ioc A (3 * X)).filter Powerful
  let D := largePowerfulInputs A X
  have hmap : ∀ n ∈ D, powerfulPart n ∈ P := by
    intro n hn
    obtain ⟨hn, hA⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hA, (Nat.le_of_dvd hn0
      (powerfulPart_dvd hn0)).trans hnX⟩, powerful_powerfulPart n⟩
  have hlarge : D.card ≤ ∑ a ∈ P, (3 * X) / a := by
    rw [card_eq_sum_card_fiberwise hmap]
    refine sum_le_sum fun a _ => ?_
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro n hn
    obtain ⟨hn, hpart⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, hnX⟩, hpart ▸ powerfulPart_dvd hn0⟩
  let tail (i : ℕ) : ℝ := powerfulReciprocal (i + (A + 1))
  have htail : Summable tail :=
    summable_powerfulReciprocal.comp_injective (fun i j h => Nat.add_right_cancel h)
  have hsum : (∑ a ∈ P, powerfulReciprocal a) ≤ ∑' i : ℕ, tail i := by
    let e : ℕ → ℕ := fun a => a - (A + 1)
    have he (a : ℕ) (ha : a ∈ P) : e a + (A + 1) = a := by
      have hA := (mem_Ioc.mp (mem_filter.mp ha).1).1
      dsimp [e]
      omega
    have hinj : Set.InjOn e (↑P : Set ℕ) := by
      intro a ha b hb h
      exact (he a ha).symm.trans ((congrArg (· + (A + 1)) h).trans (he b hb))
    have hsum : ∑ i ∈ P.image e, tail i = ∑ a ∈ P, powerfulReciprocal a := by
      rw [sum_image hinj]
      exact sum_congr rfl (fun a ha => congrArg powerfulReciprocal (he a ha))
    rw [← hsum]
    exact htail.sum_le_tsum _ (fun _ _ => powerfulReciprocal_nonneg _)
  have hreal : (0 : ℝ) < X := by exact_mod_cast hX
  change (D.card : ℝ) / X ≤ 3 * ∑' i : ℕ, tail i
  calc
    _ ≤ (∑ a ∈ P, (((3 * X) / a : ℕ) : ℝ)) / X := by
      apply div_le_div_of_nonneg_right _ hreal.le
      exact_mod_cast hlarge
    _ ≤ (∑ a ∈ P, (3 * (X : ℝ)) * powerfulReciprocal a) / X := by
      apply div_le_div_of_nonneg_right _ hreal.le
      refine sum_le_sum fun a ha => ?_
      obtain ⟨haI, haP⟩ := mem_filter.mp ha
      have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp haI).1
      have hap : (0 : ℝ) < a := by exact_mod_cast ha0
      rw [powerfulReciprocal_eq haP, mul_one_div]
      apply (le_div_iff₀ hap).mpr
      exact_mod_cast Nat.div_mul_le_self (3 * X) a
    _ = 3 * ∑ a ∈ P, powerfulReciprocal a := by
      rw [← mul_sum]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

private theorem offBandInputs_card_le (A X : ℕ) :
    (offBandInputs A X).card ≤ (smallPowerful A).card *
      (((Icc 1 (3 * X)).filter fun n => omegaRadius X <
        |(n.primeFactors.card : ℝ) - omegaCenter X|).card) := by
  classical
  let P := smallPowerful A
  let D := offBandInputs A X
  let B := (Icc 1 (3 * X)).filter fun n => omegaRadius X <
    |(n.primeFactors.card : ℝ) - omegaCenter X|
  have hmap : ∀ n ∈ D, powerfulPart n ∈ P := fun _ hn => (mem_filter.mp hn).2.1
  change D.card ≤ P.card * B.card
  rw [card_eq_sum_card_fiberwise hmap, ← sum_const_nat (s := P) (fun _ _ => rfl)]
  refine sum_le_sum fun a _ => ?_
  apply card_le_card_of_injOn squarefreePart
  · intro n hn
    obtain ⟨hn, hpart⟩ := mem_filter.mp hn
    obtain ⟨hn, _, hband⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := mem_Icc.mp hn
    have hb0 : 0 < squarefreePart n := Nat.pos_of_ne_zero (squarefreePart_ne_zero n)
    have hdiv : squarefreePart n ∣ n :=
      ⟨powerfulPart n, by rw [mul_comm, powerfulPart_mul_squarefreePart hn0]⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hb0, (Nat.le_of_dvd hn0 hdiv).trans hnX⟩,
      lt_of_not_ge (fun h => hband (mem_omegaBand_of_abs_le h))⟩
  · intro n hn m hm h
    have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
    have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    rw [← powerfulPart_mul_squarefreePart hn0, ← powerfulPart_mul_squarefreePart hm0,
      (mem_filter.mp hn).2, (mem_filter.mp hm).2, h]

private theorem sum_inv_smallPowerful_le (A : ℕ) :
    (∑ a ∈ smallPowerful A, 1 / (a : ℝ)) ≤ 3 := by
  classical
  calc
    _ = ∑ a ∈ smallPowerful A, powerfulReciprocal a := by
      refine sum_congr rfl fun a ha => ?_
      exact (powerfulReciprocal_eq (mem_filter.mp ha).2).symm
    _ ≤ _ := (summable_powerfulReciprocal.sum_le_tsum _
      (fun a _ => powerfulReciprocal_nonneg a)).trans
      tsum_powerfulReciprocal_le

/-! ## Translation to the cofactor windows -/

private theorem sum_comp_div_sub_le {a d : ℕ} (ha : 0 < a) {U V : Finset ℕ}
    (hmin : ∀ u ∈ U, d ≤ u) (hmap : ∀ u ∈ U, (u - d) / a ∈ V)
    {f : ℕ → ℝ} (hf : ∀ v ∈ V, 0 ≤ f v) :
    (∑ u ∈ U, f ((u - d) / a)) ≤ (a : ℝ) * ∑ v ∈ V, f v := by
  let r := fun u : ℕ => (u - d) / a
  have hcard (v : ℕ) : (U.filter (fun u => r u = v)).card ≤ a := by
    calc
      _ ≤ (Ico (a * v + d) (a * (v + 1) + d)).card := by
        apply card_le_card
        intro u hu
        obtain ⟨hu, hur⟩ := mem_filter.mp hu
        have hd := hmin u hu
        have hlo := (Nat.le_div_iff_mul_le ha).mp (show v ≤ (u - d) / a by
          change v ≤ r u
          omega)
        have hhi := (Nat.div_lt_iff_lt_mul ha).mp (show (u - d) / a < v + 1 by
          change r u < v + 1
          omega)
        rw [Nat.mul_comm v a] at hlo
        rw [Nat.mul_comm (v + 1) a] at hhi
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      _ = a := by simp only [Nat.card_Ico, Nat.mul_succ]; omega
  change (∑ u ∈ U, f (r u)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap (fun u => f (r u)), mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hsum : ∑ u ∈ U.filter (fun u => r u = v), f (r u) =
      ∑ _u ∈ U.filter (fun u => r u = v), f v := by
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [hsum, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard v) (hf v hv)

private theorem cofactor_offset {a b d u h : ℕ} (ha : 0 < a) (hd : d ≤ u)
    (hl : u < a * b + d) (hh : a * b + d ≤ u + h) :
    let r := (u - d) / a
    let H := h / a + 1
    b - r ∈ Ico 1 (H + 1) ∧ r + (b - r) = b := by
  dsimp only
  let r := (u - d) / a
  have hlow : r < b := (Nat.div_lt_iff_lt_mul ha).mpr (by
    rw [Nat.mul_comm]
    omega)
  have hhigh : b ≤ r + (h / a + 1) := by
    by_contra! hb
    have hmul := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hb)
    simp only [Nat.mul_succ, Nat.mul_add] at hmul
    have hr : a * r + (u - d) % a = u - d := Nat.div_add_mod _ _
    have hhdiv := Nat.div_add_mod h a
    have hrmod := Nat.mod_lt (u - d) ha
    have hhmod := Nat.mod_lt h ha
    omega
  exact ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩

private noncomputable def boundaryWidth (A X : ℕ) : ℕ :=
  ⌈(A : ℝ) * Real.log (X : ℝ) ^ 2⌉₊

private noncomputable def coreStarts (A X : ℕ) : Finset ℕ :=
  (Ico X (2 * X)).filter fun u => X + boundaryWidth A X ≤ u ∧ u < 2 * X - 2 * A

private theorem boundaryStarts_card_le (A X : ℕ) :
    ((Ico X (2 * X)) \ coreStarts A X).card ≤ boundaryWidth A X + 2 * A := by
  have hsub : (Ico X (2 * X)) \ coreStarts A X ⊆
      Ico X (X + boundaryWidth A X) ∪ Ico (2 * X - 2 * A) (2 * X) := by
    intro u hu
    obtain ⟨hu, hcore⟩ := mem_sdiff.mp hu
    obtain ⟨hXl, hXu⟩ := mem_Ico.mp hu
    by_cases hlow : X + boundaryWidth A X ≤ u
    · refine mem_union_right _ (mem_Ico.mpr ⟨?_, hXu⟩)
      exact le_of_not_gt (fun hhi => hcore (mem_filter.mpr ⟨hu, hlow, hhi⟩))
    · exact mem_union_left _ (mem_Ico.mpr ⟨hXl, lt_of_not_ge hlow⟩)
  apply (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  simp only [Nat.card_Ico]
  omega

private theorem tendsto_boundaryWidth_div (A : ℕ) :
    Tendsto (fun X : ℕ => ((boundaryWidth A X : ℝ) + 2 * A) / X) atTop (𝓝 0) := by
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ 2 / (X : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hcoarse : Tendsto (fun X : ℕ => (A : ℝ) * (Real.log (X : ℝ) ^ 2 / X) +
      (1 + 2 * A) / X) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlog.const_mul (A : ℝ)).add
      (tendsto_const_div_atTop_nhds_zero_nat (1 + 2 * (A : ℝ)))
  refine tendsto_const_nhds.squeeze' hcoarse
    (Eventually.of_forall fun X => by positivity) (Eventually.of_forall fun X => ?_)
  rw [← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * Real.log (X : ℝ) ^ 2 by positivity)
  unfold boundaryWidth
  linarith

private def classShift (a k : ℕ) : ℕ := tauShift a * 2 ^ k

private theorem classShift_le_boundaryWidth {A X a k : ℕ}
    (hX : 1 < X) (hell : 1 ≤ omegaCenter X) (ha : a ∈ smallPowerful A)
    (hk : k ∈ omegaBand X) : classShift a k ≤ boundaryWidth A X := by
  classical
  have haA : tauShift a ≤ A :=
    (Nat.card_divisors_le_self a).trans (mem_Icc.mp (mem_filter.mp ha).1).2
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hk' := omegaBand_le hell hk
  have hpow : (2 : ℝ) ^ k ≤ Real.log (X : ℝ) ^ 2 := by
    calc
      _ = Real.exp (Real.log 2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
      _ ≤ Real.exp (2 * omegaCenter X) := by
        apply Real.exp_le_exp.mpr
        have hlog2 : Real.log 2 ≤ 1 := by
          simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
            Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
        calc
          _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg _)
          _ ≤ _ := by simpa only [one_mul] using hk'
      _ = _ := by
        unfold omegaCenter
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog, mul_comm]
        norm_num
  have htau : (tauShift a : ℝ) ≤ A := by exact_mod_cast haA
  have hshift : (classShift a k : ℝ) ≤ (A : ℝ) * Real.log (X : ℝ) ^ 2 := by
    simp only [classShift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul htau hpow (by positivity) (Nat.cast_nonneg A)
  have hbound : (classShift a k : ℝ) ≤ (boundaryWidth A X : ℝ) :=
    hshift.trans (Nat.le_ceil _)
  exact_mod_cast hbound

private theorem cofactor_start_mem {A X a k u : ℕ} (hX : 1 < X)
    (hell : 1 ≤ omegaCenter X) (ha : a ∈ smallPowerful A) (hk : k ∈ omegaBand X)
    (hu : u ∈ coreStarts A X) :
    classShift a k ≤ u ∧ (u - classShift a k) / a ∈ Ico (X / a) (2 * (X / a)) := by
  classical
  have hal : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have hau : a ≤ A := (mem_Icc.mp (mem_filter.mp ha).1).2
  have hd := classShift_le_boundaryWidth hX hell ha hk
  obtain ⟨_, hlu, huu⟩ := mem_filter.mp hu
  have hdl : classShift a k ≤ u := by omega
  refine ⟨hdl, mem_Ico.mpr ⟨?_, ?_⟩⟩
  · apply (Nat.le_div_iff_mul_le hal).mpr
    have hh := Nat.div_mul_le_self X a
    omega
  · apply (Nat.div_lt_iff_lt_mul hal).mpr
    have hh := Nat.div_add_mod' X a
    have hr := Nat.mod_lt X hal
    rw [Nat.mul_assoc]
    omega

/-! ## Mean error of the translated Fourier majorants -/

private noncomputable def phaseError (δ : ℝ) (Y H v : ℕ) : ℝ :=
  ∫ θ in -δ..δ, ‖shortOmegaPhaseMean H v θ - dyadicOmegaPhaseMean Y θ‖

private theorem phaseError_nonneg {δ : ℝ} (hδ : 0 < δ) (Y H v : ℕ) :
    0 ≤ phaseError δ Y H v :=
  intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => norm_nonneg _)

private theorem sum_phaseError {δ : ℝ} {Y H : ℕ} (hY : 0 < Y) :
    (∑ v ∈ Ico Y (2 * Y), phaseError δ Y H v) =
      (Y : ℝ) * omegaPhaseComparisonCost δ Y H := by
  unfold omegaPhaseComparisonCost
  rw [Finset.expect_eq_sum_div_card, Nat.card_Ico, show 2 * Y - Y = Y by omega]
  change (∑ v ∈ Ico Y (2 * Y), phaseError δ Y H v) =
    (Y : ℝ) * ((∑ v ∈ Ico Y (2 * Y), phaseError δ Y H v) / (Y : ℝ))
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  exact (mul_div_cancel₀ _ hYr).symm

private theorem short_level_count_le_majorant (δ : ℝ) (H v k : ℕ) :
    (((Ico 1 (H + 1)).filter fun j => (v + j).primeFactors.card = k).card : ℝ) ≤
      (H : ℝ) * shortOmegaMajorantMean δ H v k := by
  classical
  rw [shortOmegaMajorantMean, Finset.expect_eq_sum_div_card, Nat.card_Ico,
    Nat.add_sub_cancel]
  by_cases hH : H = 0
  · simp [hH]
  have hreal : (H : ℝ) ≠ 0 := by exact_mod_cast hH
  rw [mul_div_cancel₀ _ hreal]
  rw [← sum_boole (R := ℝ)]
  refine sum_le_sum fun j _ => ?_
  simpa only [sub_eq_zero, Nat.cast_inj] using
    indicator_le_fourierMajorant δ ((v + j).primeFactors.card - (k : ℤ))

private noncomputable def retainedError (δ : ℝ) (A X u : ℕ) : ℝ :=
  ∑ a ∈ smallPowerful A, ∑ k ∈ omegaBand X,
    phaseError δ (X / a) (tauWidth X / a + 1) ((u - classShift a k) / a)

private theorem retainedError_nonneg {δ : ℝ} (hδ : 0 < δ) (A X u : ℕ) :
    0 ≤ retainedError δ A X u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => phaseError_nonneg hδ _ _ _

private theorem sum_retainedError_le {δ : ℝ} {A X : ℕ} (hδ : 0 < δ) (hX : 1 < X)
    (hAX : A ≤ X) (hell : 1 ≤ omegaCenter X) :
    (∑ u ∈ coreStarts A X, retainedError δ A X u) / (X : ℝ) ≤
      ∑ a ∈ smallPowerful A, ((omegaBand X).card : ℝ) *
        omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1) := by
  classical
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  apply (div_le_iff₀ hXr).mpr
  unfold retainedError
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [sum_comm]
  let Y := X / a
  let H := tauWidth X / a + 1
  have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have haX : a ≤ X := (mem_Icc.mp (mem_filter.mp ha).1).2.trans hAX
  have hY : 0 < Y := by
    change 1 ≤ X / a
    exact (Nat.le_div_iff_mul_le ha0).mpr (by simpa)
  calc
    _ ≤ ∑ _k ∈ omegaBand X, (a : ℝ) * ∑ v ∈ Ico Y (2 * Y), phaseError δ Y H v := by
      refine sum_le_sum fun k hk => ?_
      exact sum_comp_div_sub_le ha0
        (fun u hu => (cofactor_start_mem hX hell ha hk hu).1)
        (fun u hu => (cofactor_start_mem hX hell ha hk hu).2)
        (fun v _ => phaseError_nonneg hδ Y H v)
    _ = ((omegaBand X).card : ℝ) *
        ((a : ℝ) * (Y : ℝ)) * omegaPhaseComparisonCost δ Y H := by
      rw [sum_phaseError hY, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have haY : (a : ℝ) * (Y : ℝ) ≤ X := by
        exact_mod_cast (Nat.mul_div_le X a)
      have hc := omegaPhaseComparisonCost_nonneg hδ.le Y H
      calc
        _ ≤ ((omegaBand X).card : ℝ) * (X : ℝ) * omegaPhaseComparisonCost δ Y H :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left haY (Nat.cast_nonneg (α := ℝ) (omegaBand X).card)) hc
        _ = _ := by ring

private noncomputable def retainedHits (A X u : ℕ) : Finset ℕ :=
  (tauHitIndices X u).filter fun n => n ∉ discardedInputs A X

private theorem retainedHits_parts {A X u n : ℕ} (hn : n ∈ retainedHits A X u) :
    powerfulPart n ∈ smallPowerful A ∧ (squarefreePart n).primeFactors.card ∈ omegaBand X := by
  classical
  obtain ⟨hn, hd⟩ := mem_filter.mp hn
  have hnI : n ∈ Icc 1 (3 * X) := (mem_filter.mp hn).1
  have hlarge : ¬ A < powerfulPart n := fun h =>
    hd (mem_union_left _ (mem_filter.mpr ⟨hnI, h⟩))
  have ha : powerfulPart n ∈ smallPowerful A := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (powerfulPart_ne_zero n), le_of_not_gt hlarge⟩,
      powerful_powerfulPart n⟩
  refine ⟨ha, ?_⟩
  by_contra hband
  exact hd (mem_union_right _ (mem_filter.mpr ⟨hnI, ha, hband⟩))

private theorem retainedHits_offset {A X a k u n : ℕ} (ha : 0 < a) (hdu : classShift a k ≤ u)
    (hn : n ∈ retainedHits A X u)
    (hpart : powerfulPart n = a) (hlevel : (squarefreePart n).primeFactors.card = k) :
    let v := (u - classShift a k) / a
    let j := squarefreePart n - v
    j ∈ Ico 1 (tauWidth X / a + 1 + 1) ∧ v + j = squarefreePart n := by
  have hhit := (mem_filter.mp hn).1
  have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp hhit).1).1
  have hprod : a * squarefreePart n = n := by
    rw [← hpart, powerfulPart_mul_squarefreePart hn0]
  have hshift : tauShift n = classShift a k := by
    change n.divisors.card = a.divisors.card * 2 ^ k
    have ht := tau_powerfulPart hn0
    rw [hpart, hlevel] at ht
    unfold tau at ht
    exact_mod_cast ht
  have hwindow := (mem_filter.mp hhit).2
  change u < n + tauShift n ∧ n + tauShift n < u + (tauWidth X) + 1 at hwindow
  rw [hshift, ← hprod] at hwindow
  exact cofactor_offset ha hdu hwindow.1 (by omega)

private theorem retainedHits_count_le_short {δ : ℝ} {A X u : ℕ}
    (hw : 0 < tauWidth X) (hX : 1 < X) (hell : 1 ≤ omegaCenter X)
    (hu : u ∈ coreStarts A X) :
    ((retainedHits A X u).card : ℝ) / (tauWidth X : ℝ) ≤
      ∑ a ∈ smallPowerful A, ((tauWidth X / a + 1 : ℕ) : ℝ) / (tauWidth X : ℝ) *
        ∑ k ∈ omegaBand X, shortOmegaMajorantMean δ (tauWidth X / a + 1)
          ((u - classShift a k) / a) k := by
  classical
  let h := tauWidth X
  let R := retainedHits A X u
  let H (a : ℕ) := h / a + 1
  let v (a k : ℕ) := (u - classShift a k) / a
  let short (a k : ℕ) : Finset ℕ :=
    (Ico 1 (H a + 1)).filter fun j => (v a k + j).primeFactors.card = k
  have hcount : R.card ≤ ∑ a ∈ smallPowerful A, ∑ k ∈ omegaBand X, (short a k).card := by
    rw [card_eq_sum_card_fiberwise (fun n hn => (retainedHits_parts hn).1)]
    refine sum_le_sum fun a ha => ?_
    rw [card_eq_sum_card_fiberwise
      (fun n hn => (retainedHits_parts (mem_filter.mp hn).1).2)]
    refine sum_le_sum fun k hk => ?_
    have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hdu := (cofactor_start_mem hX hell ha hk hu).1
    apply card_le_card_of_injOn (fun n => squarefreePart n - v a k)
    · intro n hn
      obtain ⟨hn, hk'⟩ := mem_filter.mp hn
      obtain ⟨hn, ha'⟩ := mem_filter.mp hn
      obtain ⟨hj, hj'⟩ := retainedHits_offset ha0 hdu hn ha' hk'
      exact mem_filter.mpr ⟨hj, by rw [show v a k + _ = squarefreePart n from hj', hk']⟩
    · intro n hn m hm heq
      obtain ⟨hn, hk₁⟩ := mem_filter.mp hn
      obtain ⟨hm, hk₂⟩ := mem_filter.mp hm
      obtain ⟨hn, ha₁⟩ := mem_filter.mp hn
      obtain ⟨hm, ha₂⟩ := mem_filter.mp hm
      have hnb := (retainedHits_offset ha0 hdu hn ha₁ hk₁).2
      have hmb := (retainedHits_offset ha0 hdu hm ha₂ hk₂).2
      have hparts : squarefreePart n = squarefreePart m :=
        hnb.symm.trans ((congrArg (v a k + ·) heq).trans hmb)
      have hn0 : 0 < n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
      rw [← powerfulPart_mul_squarefreePart hn0, ← powerfulPart_mul_squarefreePart hm0,
        ha₁, ha₂, hparts]
  have hreal : (0 : ℝ) < h := by exact_mod_cast hw
  change (R.card : ℝ) / h ≤ ∑ a ∈ smallPowerful A, (H a : ℝ) / h *
    ∑ k ∈ omegaBand X, shortOmegaMajorantMean δ (H a) (v a k) k
  calc
    _ ≤ (∑ a ∈ smallPowerful A, ∑ k ∈ omegaBand X, ((short a k).card : ℝ)) / h := by
      apply div_le_div_of_nonneg_right _ hreal.le
      exact_mod_cast hcount
    _ ≤ (∑ a ∈ smallPowerful A, (H a : ℝ) *
        ∑ k ∈ omegaBand X, shortOmegaMajorantMean δ (H a) (v a k) k) / h := by
      apply div_le_div_of_nonneg_right _ hreal.le
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun k _ => short_level_count_le_majorant δ (H a) (v a k) k
    _ = _ := by
      rw [sum_div]
      exact sum_congr rfl fun a _ => by ring

private theorem cofactorWidth_ratio_le {a h : ℕ} (ha : 0 < a) (hh : 0 < h) :
    (((h / a + 1 : ℕ) : ℝ) / (h : ℝ)) ≤ 1 / (a : ℝ) + 1 / (h : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hle : ((h / a : ℕ) : ℝ) ≤ (h : ℝ) / (a : ℝ) := by
    apply (le_div_iff₀ ha').mpr
    exact_mod_cast Nat.div_mul_le_self h a
  have hdiv : ((h / a : ℕ) : ℝ) / (h : ℝ) ≤ 1 / (a : ℝ) := by
    calc
      _ ≤ ((h : ℝ) / a) / h := div_le_div_of_nonneg_right hle hh'.le
      _ = _ := by field_simp
  simpa only [Nat.cast_add, Nat.cast_one, add_div] using
    add_le_add hdiv (le_refl (1 / (h : ℝ)))

private theorem retainedHits_count_le {δ : ℝ} {A X u : ℕ} (hδ : 0 < δ)
    (hw : 0 < tauWidth X) (hX : 1 < X)
    (hell : 1 ≤ omegaCenter X) (hu : u ∈ coreStarts A X) :
    ((retainedHits A X u).card : ℝ) / (tauWidth X : ℝ) ≤
      3 * fourierMajorantMass δ +
      fourierMajorantMass δ * (smallPowerful A).card / (tauWidth X : ℝ) +
      2 / δ * retainedError δ A X u := by
  classical
  let M := fourierMajorantMass δ
  let h := tauWidth X
  let H (a : ℕ) := h / a + 1
  let v (a k : ℕ) := (u - classShift a k) / a
  let E (a : ℕ) := ∑ k ∈ omegaBand X, phaseError δ (X / a) (H a) (v a k)
  have hM : 0 ≤ M := zero_le_one.trans (one_le_fourierMajorantMass hδ)
  have hreal : (1 : ℝ) ≤ h := by exact_mod_cast hw
  refine (retainedHits_count_le_short (δ := δ) hw hX hell hu).trans ?_
  change (∑ a ∈ smallPowerful A, (H a : ℝ) / h *
      ∑ k ∈ omegaBand X, shortOmegaMajorantMean δ (H a) (v a k) k) ≤ _
  calc
    _ ≤ ∑ a ∈ smallPowerful A, (M * (1 / (a : ℝ)) + M / h + 2 / δ * E a) := by
      refine sum_le_sum fun a ha => ?_
      have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
      have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
      have hfactor := cofactorWidth_ratio_le ha0 hw
      have hfactor' : (H a : ℝ) / h ≤ 2 := by
        apply hfactor.trans
        have h1 : 1 / (a : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr ha1
        have h2 : 1 / (h : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hreal
        linarith
      have hE : 0 ≤ E a := sum_nonneg fun k _ => phaseError_nonneg hδ _ _ _
      have hmajorant : (∑ k ∈ omegaBand X,
          shortOmegaMajorantMean δ (H a) (v a k) k) ≤ M + E a / δ := by
        refine (sum_le_sum fun k _ =>
          shortOmegaMajorantMean_le_dyadic_add hδ (X / a) (H a) (v a k) k).trans ?_
        rw [sum_add_distrib, ← sum_div]
        exact add_le_add (sum_dyadicOmegaMajorantMean_le_mass hδ (X / a) (omegaBand X)) le_rfl
      calc
        _ ≤ (H a : ℝ) / h * (M + E a / δ) :=
          mul_le_mul_of_nonneg_left hmajorant (by positivity)
        _ = (H a : ℝ) / h * M + (H a : ℝ) / h * (E a / δ) := mul_add _ _ _
        _ ≤ (1 / (a : ℝ) + 1 / (h : ℝ)) * M + 2 * (E a / δ) :=
          add_le_add (mul_le_mul_of_nonneg_right hfactor hM)
            (mul_le_mul_of_nonneg_right hfactor' (div_nonneg hE hδ.le))
        _ = _ := by ring
    _ = M * (∑ a ∈ smallPowerful A, 1 / (a : ℝ)) +
        M * (smallPowerful A).card / (h : ℝ) + 2 / δ * retainedError δ A X u := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      have hE : (∑ a ∈ smallPowerful A, E a) = retainedError δ A X u := rfl
      rw [hE]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (sum_inv_smallPowerful_le A) hM
      linarith

/-! ## Exceptional starts and the block limit -/

private noncomputable def largeErrorStarts (δ : ℝ) (A X : ℕ) : Finset ℕ :=
  (coreStarts A X).filter fun u => 1 < 2 / δ * retainedError δ A X u

private theorem largeErrorStarts_card_le {δ : ℝ} (hδ : 0 < δ) (A X : ℕ) :
    ((largeErrorStarts δ A X).card : ℝ) ≤
      2 / δ * ∑ u ∈ coreStarts A X, retainedError δ A X u := by
  let E := largeErrorStarts δ A X
  calc
    _ = ∑ _u ∈ E, (1 : ℝ) := by simp [E]
    _ ≤ ∑ u ∈ E, 2 / δ * retainedError δ A X u :=
      sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
    _ ≤ ∑ u ∈ coreStarts A X, 2 / δ * retainedError δ A X u := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => ?_
      exact mul_nonneg (by positivity) (retainedError_nonneg hδ A X u)
    _ = _ := by rw [mul_sum]

private theorem integerOverloads_count_le {δ : ℝ} {A C X : ℕ}
    (hδ : 0 < δ) (hw : 0 < tauWidth X) (hX : 1 < X)
    (hell : 1 ≤ omegaCenter X)
    (hC : 3 * fourierMajorantMass δ + 3 ≤ (C : ℝ))
    (hcap : (fourierMajorantMass δ * (smallPowerful A).card + 1) / (tauWidth X : ℝ) ≤ 1) :
    ((integerOverloads C X).card : ℝ) ≤
      (boundaryWidth A X : ℝ) + 2 * A + (discardedInputs A X).card +
        2 / δ * ∑ u ∈ coreStarts A X, retainedError δ A X u := by
  classical
  let U := Ico X (2 * X)
  let E := largeErrorStarts δ A X
  let D := discardedInputs A X
  let J := exceptionalShiftStarts tauShift U D (tauWidth X)
  let B := U \ coreStarts A X
  have hsub : integerOverloads C X ⊆ B ∪ J ∪ E := by
    intro u hu
    obtain ⟨huU, hover⟩ := mem_filter.mp hu
    by_cases huc : u ∈ coreStarts A X
    swap
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨huU, huc⟩))
    by_cases huJ : u ∈ J
    · exact mem_union_left _ (mem_union_right _ huJ)
    by_cases huE : u ∈ E
    · exact mem_union_right _ huE
    exfalso
    let bad := (tauHitIndices X u).filter (· ∈ D)
    have hb : bad.card ≤ tauWidth X + 1 := by
      have hsub : bad ⊆ D.filter (shiftWindow tauShift (tauWidth X) u) := by
        intro n hn
        obtain ⟨hn, hd⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hd, (mem_filter.mp hn).2⟩
      refine (card_le_card hsub).trans ?_
      have hb : ¬ tauWidth X + 1 <
          (D.filter (shiftWindow tauShift (tauWidth X) u)).card :=
        fun h => huJ (mem_filter.mpr ⟨huU, h⟩)
      omega
    have herr : 2 / δ * retainedError δ A X u ≤ 1 :=
      le_of_not_gt fun h => huE (mem_filter.mpr ⟨huc, h⟩)
    have hs : (tauHitIndices X u).card = bad.card + (retainedHits A X u).card :=
      (card_filter_add_card_filter_not (s := tauHitIndices X u) (· ∈ D)).symm
    have hsr : ((tauHitIndices X u).card : ℝ) =
        (bad.card : ℝ) + ((retainedHits A X u).card : ℝ) := by exact_mod_cast hs
    have hwr : (0 : ℝ) < tauWidth X := by exact_mod_cast hw
    have hbr : (bad.card : ℝ) / (tauWidth X : ℝ) ≤ 1 + 1 / (tauWidth X : ℝ) := by
      have hbound : (bad.card : ℝ) ≤ (tauWidth X : ℝ) + 1 := by exact_mod_cast hb
      calc
        _ ≤ ((tauWidth X : ℝ) + 1) / (tauWidth X : ℝ) :=
          div_le_div_of_nonneg_right hbound hwr.le
        _ = _ := by rw [add_div, div_self hwr.ne']
    have hbound : ((tauHitIndices X u).card : ℝ) / (tauWidth X : ℝ) ≤
        3 * fourierMajorantMass δ + 3 := by
      rw [hsr, add_div]
      rw [add_div] at hcap
      linarith [retainedHits_count_le hδ hw hX hell huc]
    have hlt : (C : ℝ) < ((tauHitIndices X u).card : ℝ) / (tauWidth X : ℝ) :=
      (lt_div_iff₀ hwr).mpr (by exact_mod_cast hover)
    linarith
  have hc : (integerOverloads C X).card ≤ B.card + J.card + E.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le _ _) _))
  have hcR : ((integerOverloads C X).card : ℝ) ≤ (B.card : ℝ) + J.card + E.card := by
    exact_mod_cast hc
  have hbR : (B.card : ℝ) ≤ (boundaryWidth A X : ℝ) + 2 * A := by
    exact_mod_cast boundaryStarts_card_le A X
  have hjR : (J.card : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast (exceptionalShiftStarts_card_le tauShift U D (tauWidth X))
  linarith [largeErrorStarts_card_le hδ A X]

private theorem tendsto_omegaCenter : Tendsto omegaCenter atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem tendsto_band_card_mul_cost {δ : ℝ} (hδ : 0 < δ) {a : ℕ}
    (hcomp : Tendsto (fun X : ℕ => omegaRadius X *
      omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((omegaBand X).card : ℝ) *
      omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1)) atTop (𝓝 0) := by
  have hup := hcomp.const_mul (4 : ℝ)
  simp only [mul_zero] at hup
  refine tendsto_const_nhds.squeeze' hup
    (Eventually.of_forall fun X => mul_nonneg (Nat.cast_nonneg _) (omegaPhaseComparisonCost_nonneg hδ.le _ _)) ?_
  filter_upwards [tendsto_omegaCenter.eventually_ge_atTop 1] with X hell
  have hr : 1 ≤ omegaRadius X := Real.one_le_rpow hell (by norm_num)
  have hcard := omegaBand_card_le hell
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (omegaPhaseComparisonCost_nonneg hδ.le _ _)

private theorem tendsto_integerOverloads {δ : ℝ} {C : ℕ}
    (hδ : 0 < δ) (hC : 3 * fourierMajorantMass δ + 3 ≤ (C : ℝ))
    (hcomp : ∀ a : ℕ, 0 < a → Tendsto (fun X : ℕ => omegaRadius X *
      omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((integerOverloads C X).card : ℝ) / X) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall (fun X => ?_), fun ε hε => ?_⟩
  · exact hb.trans_le (by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((tendsto_order.1 tendsto_powerfulReciprocal_tail).2 (ε / 6) (by positivity))
  let P := smallPowerful A
  let offBand (X : ℕ) := ((Icc 1 (3 * X)).filter fun n => omegaRadius X <
    |(n.primeFactors.card : ℝ) - omegaCenter X|)
  let error (X : ℕ) := ∑ a ∈ P, ((omegaBand X).card : ℝ) *
    omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1)
  have hE : Tendsto error atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum P (fun a ha =>
      tendsto_band_card_mul_cost hδ
        (hcomp a (mem_Icc.mp (mem_filter.mp ha).1).1))
  have hB : Tendsto (fun X : ℕ => ((offBand X).card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_omegaBandExceptions_prefix (c := 3) (by decide)
  have hBD := (tendsto_boundaryWidth_div A).add (hB.const_mul (P.card : ℝ))
  have hrest := hBD.add (hE.const_mul (2 / δ))
  simp only [mul_zero, add_zero] at hrest
  have hcapT : Tendsto (fun X : ℕ => (fourierMajorantMass δ * (P.card : ℝ) + 1) /
      (tauWidth X : ℝ)) atTop (𝓝 0) := by
    have hwidth := (tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_tauWidth
    exact hwidth.const_div_atTop _
  filter_upwards [
    (tendsto_order.1 hrest).2 (ε / 2) (by positivity),
    (tendsto_order.1 hcapT).2 1 zero_lt_one,
    tendsto_tauWidth.eventually_gt_atTop 0,
    tendsto_omegaCenter.eventually_ge_atTop 1,
    eventually_ge_atTop A, eventually_gt_atTop (1 : ℕ)] with X hrest hcap hw hell hAX hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hcount := integerOverloads_count_le hδ hw hX hell hC hcap.le
  have htranslated := sum_retainedError_le hδ hX hAX hell
  have hdiscard : ((discardedInputs A X).card : ℝ) / X ≤
      3 * (∑' i : ℕ, powerfulReciprocal (i + (A + 1))) +
        (P.card : ℝ) * (((offBand X).card : ℝ) / X) := by
    have hsplit : (discardedInputs A X).card ≤
        (largePowerfulInputs A X).card + (offBandInputs A X).card :=
      card_union_le _ _
    have hsplitR : ((discardedInputs A X).card : ℝ) ≤
        ((largePowerfulInputs A X).card : ℝ) + ((offBandInputs A X).card : ℝ) := by
      exact_mod_cast hsplit
    have hband : ((offBandInputs A X).card : ℝ) ≤ (P.card : ℝ) * (offBand X).card := by
      exact_mod_cast offBandInputs_card_le A X
    calc
      _ ≤ (((largePowerfulInputs A X).card : ℝ) + ((offBandInputs A X).card : ℝ)) / X :=
        div_le_div_of_nonneg_right hsplitR hXr.le
      _ ≤ _ := by
        rw [add_div, ← mul_div_assoc]
        exact add_le_add (largePowerfulInputs_card_le (show 0 < X by omega))
          (div_le_div_of_nonneg_right hband hXr.le)
  have hbound : ((integerOverloads C X).card : ℝ) / X ≤
      ((boundaryWidth A X : ℝ) + 2 * A) / X + ((discardedInputs A X).card : ℝ) / X +
        2 / δ * ((∑ u ∈ coreStarts A X, retainedError δ A X u) / (X : ℝ)) := by
    calc
      _ ≤ ((boundaryWidth A X : ℝ) + 2 * A + (discardedInputs A X).card +
          2 / δ * ∑ u ∈ coreStarts A X, retainedError δ A X u) / X :=
        div_le_div_of_nonneg_right hcount hXr.le
      _ = _ := by ring
  have htranslated' := mul_le_mul_of_nonneg_left htranslated (show 0 ≤ 2 / δ by positivity)
  have htail := hA A le_rfl
  dsimp [error] at hrest
  linarith

/-- A phase comparison with an error summable over the retained levels gives
the divisor-function window bound. -/
theorem tauWindowBound_of_phaseComparison {δ : ℝ} (hδ : 0 < δ)
    (hcomp : ∀ a : ℕ, 0 < a →
      Tendsto (fun X : ℕ => (Real.log (Real.log (X : ℝ))) ^ (3 / 4 : ℝ) *
        omegaPhaseComparisonCost δ (X / a) (tauWidth X / a + 1)) atTop (𝓝 0)) :
    TauWindowBound := by
  obtain ⟨C, hC⟩ := exists_nat_gt (3 * fourierMajorantMass δ + 3)
  have hC2 : 2 ≤ C := by
    have hM := one_le_fourierMajorantMass hδ
    exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  refine ⟨C, hC2, ?_⟩
  have hbound := tendsto_integerOverloads hδ hC.le hcomp
  have hbase : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hupper := hbound.comp hbase
  change Tendsto (fun j : ℕ => ((integerOverloads C (2 ^ j)).card : ℝ) /
    (((2 : ℕ) ^ j : ℕ) : ℝ)) atTop (𝓝 0) at hupper
  push_cast at hupper
  refine tendsto_const_nhds.squeeze' hupper (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hbase.eventually eventually_tauWidth_le] with j hle
  exact div_le_div_of_nonneg_right (volume_tauOverloadStarts_le hle) (by positivity)

end Erdos122.Tau
