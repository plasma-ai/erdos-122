module

public import Erdos122.RatioApprox
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Shifted counts for periodic approximations

For a nonnegative periodic ratio, each residue class contributes up to a
separate linear cutoff. The mean error bounds the number of indices where
the original ratio differs significantly from its approximation. All other
indices are handled by slightly moving the cutoff.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos122

private noncomputable def ratioIndices (g : ℕ → ℝ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) * (1 + g n) ≤ x)

private theorem mem_ratioIndices {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {x : ℝ} {n : ℕ} :
    n ∈ ratioIndices g x ↔ 0 < n ∧ (n : ℝ) * (1 + g n) ≤ x := by
  classical
  rw [ratioIndices, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · exact fun ⟨⟨hn, _⟩, h⟩ => ⟨hn, h⟩
  · rintro ⟨hn, h⟩
    have hn' : (n : ℝ) ≤ x :=
      (le_mul_of_one_le_right (by positivity) (by linarith [hg n])).trans h
    exact ⟨⟨hn, Nat.le_floor hn'⟩, h⟩

private theorem residue_count_error {P r K : ℕ} (hP : 0 < P) (hr : r < P) :
    |(((Finset.Icc 1 K).filter (fun n => n % P = r)).card : ℝ) -
      (K : ℝ) / P| ≤ 2 := by
  classical
  let s := (Finset.Icc 1 K).filter (fun n => n % P = r)
  let t := (Finset.range K).filter (fun n => n % P = r)
  have hst : s ⊆ insert K t := by
    intro n hn
    obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hn).2 with hlt | heq
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmod⟩)
    · simp [heq]
  have hts : t ⊆ insert 0 s := by
    intro n hn
    obtain ⟨hn, hmod⟩ := Finset.mem_filter.mp hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, (Finset.mem_range.mp hn).le⟩, hmod⟩)
  have hst' : (s.card : ℝ) ≤ t.card + 1 := by
    exact_mod_cast (Finset.card_le_card hst).trans (Finset.card_insert_le ..)
  have hts' : (t.card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast (Finset.card_le_card hts).trans (Finset.card_insert_le ..)
  have ht : t.card = K / P + if r < K % P then 1 else 0 := by
    simpa [t, Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.count_eq_card_filter_range] using
      (Nat.count_modEq_card (b := K) hP r)
  have hlo : ((K / P : ℕ) : ℝ) ≤ (t.card : ℝ) := by
    exact_mod_cast (show K / P ≤ t.card by rw [ht]; omega)
  have hhi : (t.card : ℝ) ≤ ((K / P : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show t.card ≤ K / P + 1 by rw [ht]; split_ifs <;> omega)
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hK : (P : ℝ) * ((K / P : ℕ) : ℝ) + ((K % P : ℕ) : ℝ) = K := by
    exact_mod_cast Nat.div_add_mod K P
  have hmod : ((K % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt K hP
  have hdivlo : ((K / P : ℕ) : ℝ) ≤ (K : ℝ) / P :=
    (le_div_iff₀ hP').2 (by nlinarith [show (0 : ℝ) ≤ ((K % P : ℕ) : ℝ) by positivity])
  have hdivhi : (K : ℝ) / P ≤ ((K / P : ℕ) : ℝ) + 1 :=
    (div_le_iff₀ hP').2 (by nlinarith)
  change |(s.card : ℝ) - (K : ℝ) / P| ≤ 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem real_residue_count_error {P r : ℕ} (hP : 0 < P) (hr : r < P)
    {y : ℝ} (hy : 0 ≤ y) :
    |(((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % P = r)).card : ℝ) -
      y / P| ≤ 3 := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hfloor : |(⌊y⌋₊ : ℝ) / P - y / P| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ P from Nat.cast_nonneg P)]
    calc
      |(⌊y⌋₊ : ℝ) - y| / P ≤ 1 / P :=
        div_le_div_of_nonneg_right (Nat.abs_floor_sub_le hy) (by positivity)
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hP')
  calc
    _ ≤ |(((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % P = r)).card : ℝ) -
          (⌊y⌋₊ : ℝ) / P| + |(⌊y⌋₊ : ℝ) / P - y / P| := abs_sub_le ..
    _ ≤ 3 := by linarith [residue_count_error (K := ⌊y⌋₊) hP hr]

private theorem periodic_count_error {P : ℕ} {g : ℕ → ℝ} (hP : 0 < P)
    (hp : Function.Periodic g P) (hg : ∀ n, 0 ≤ g n) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
      ∀ x : ℝ, 0 ≤ x → |((ratioIndices g x).card : ℝ) - x * κ| ≤ 3 * (P : ℝ) := by
  classical
  let κ := (∑ r ∈ Finset.range P, 1 / (1 + g r)) / (P : ℝ)
  have hκ₀ : 0 ≤ κ := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun r _ => div_nonneg zero_le_one (add_nonneg zero_le_one (hg r))
  have hκ₁ : κ ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast hP)).2
    simpa using (Finset.sum_le_sum fun r (_ : r ∈ Finset.range P) =>
      (div_le_iff₀ (by linarith [hg r] : 0 < 1 + g r)).2 (by linarith [hg r]) :
        (∑ r ∈ Finset.range P, 1 / (1 + g r)) ≤ ∑ _r ∈ Finset.range P, (1 : ℝ))
  refine ⟨κ, hκ₀, hκ₁, fun x hx => ?_⟩
  let fiber (r : ℕ) := (Finset.Icc 1 ⌊x / (1 + g r)⌋₊).filter (fun n => n % P = r)
  have hcount : (ratioIndices g x).card = ∑ r ∈ Finset.range P, (fiber r).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n : ℕ => n % P)
      (t := Finset.range P) (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hP))]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ext n
    simp only [fiber, Finset.mem_filter, mem_ratioIndices hg, Finset.mem_Icc]
    by_cases heq : n % P = r
    · have hng : g n = g r := by rw [← hp.map_mod_nat n, heq]
      have hg' : 0 < 1 + g r := by linarith [hg r]
      simp [heq, hng, Nat.le_floor_iff (div_nonneg hx hg'.le), le_div_iff₀ hg',
        Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    · simp [heq]
  have hlinear : x * κ = ∑ r ∈ Finset.range P, (x / (1 + g r)) / (P : ℝ) := by
    simp only [κ, div_eq_mul_inv, one_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [hcount, Nat.cast_sum, hlinear, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.range P,
        |((fiber r).card : ℝ) - (x / (1 + g r)) / (P : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range P, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      exact real_residue_count_error hP (Finset.mem_range.mp hr)
        (div_nonneg hx (add_nonneg zero_le_one (hg r)))
    _ = 3 * (P : ℝ) := by simp [mul_comm]

private theorem cast_card_le_add {s t u : Finset ℕ} (h : s ⊆ t ∪ u) :
    (s.card : ℝ) ≤ (t.card : ℝ) + (u.card : ℝ) := by
  exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le t u)

private theorem count_comparison {f g : ℕ → ℝ}
    (hg : ∀ n, 0 ≤ g n) (N : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hmean : ∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ (δ * δ) * (N : ℝ)) :
    ((ratioIndices g ((1 - δ) * (N : ℝ))).card : ℝ) ≤
      (cumulative f N : ℝ) + δ * (N : ℝ) ∧
    (cumulative f N : ℝ) ≤
      ((ratioIndices g ((1 + δ) * (N : ℝ))).card : ℝ) + δ * (N : ℝ) := by
  classical
  let initial := Finset.Icc 1 N
  let counted := initial.filter (fun n : ℕ => (n : ℝ) + f n ≤ (N : ℝ))
  let error := fun n : ℕ => |f n / (n : ℝ) - g n|
  let bad := initial.filter (fun n => δ < error n)
  have hbad : (bad.card : ℝ) ≤ δ * (N : ℝ) := by
    apply (mul_le_mul_iff_right₀ hδ).1
    calc
      δ * (bad.card : ℝ) = ∑ _n ∈ bad, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ n ∈ bad, error n := Finset.sum_le_sum fun _ hn => (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ initial, error n := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ δ * (δ * (N : ℝ)) := by simpa only [mul_assoc] using hmean
  have hgood (n : ℕ) (hn : n ∈ initial) (hnb : n ∉ bad) :
      |(n : ℝ) + f n - (n : ℝ) * (1 + g n)| ≤ δ * (N : ℝ) := by
    have he : error n ≤ δ := le_of_not_gt fun he => hnb (Finset.mem_filter.mpr ⟨hn, he⟩)
    have hmem := Finset.mem_Icc.mp hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hmem.1)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hmem.2
    have heq : (n : ℝ) + f n - (n : ℝ) * (1 + g n) =
        (n : ℝ) * (f n / (n : ℝ) - g n) := by
      rw [mul_sub, mul_div_cancel₀ _ hpos.ne']
      ring
    rw [heq, abs_mul, abs_of_pos hpos]
    change (n : ℝ) * error n ≤ δ * (N : ℝ)
    exact (mul_le_mul_of_nonneg_left he hpos.le).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hnN hδ.le)
  have hlower : ratioIndices g ((1 - δ) * (N : ℝ)) ⊆ counted ∪ bad := by
    intro n hn
    obtain ⟨hn0, hshift⟩ := (mem_ratioIndices hg).1 hn
    have hnN : (n : ℝ) ≤ N := calc
      (n : ℝ) ≤ (n : ℝ) * (1 + g n) :=
        le_mul_of_one_le_right (by positivity) (by linarith [hg n])
      _ ≤ (1 - δ) * (N : ℝ) := hshift
      _ ≤ N := by nlinarith [show (0 : ℝ) ≤ N by positivity]
    have hnpre : n ∈ initial := Finset.mem_Icc.mpr ⟨hn0, by exact_mod_cast hnN⟩
    by_cases hnb : n ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hnb)
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hnpre, ?_⟩))
      have he := le_trans (le_abs_self _) (hgood n hnpre hnb)
      linarith
  have hupper : counted ⊆ ratioIndices g ((1 + δ) * (N : ℝ)) ∪ bad := by
    intro n hn
    obtain ⟨hnpre, hshift⟩ := Finset.mem_filter.mp hn
    by_cases hnb : n ∈ bad
    · exact Finset.mem_union.mpr (Or.inr hnb)
    · refine Finset.mem_union.mpr (Or.inl ((mem_ratioIndices hg).2
        ⟨(Finset.mem_Icc.mp hnpre).1, ?_⟩))
      have he := (abs_le.mp (hgood n hnpre hnb)).1
      linarith
  constructor
  · exact (cast_card_le_add hlower).trans (add_le_add_right hbad _)
  · exact (cast_card_le_add hupper).trans (add_le_add_right hbad _)

private theorem normalized_count_error {f g : ℕ → ℝ} {P : ℕ}
    (hP : 0 < P) (hp : Function.Periodic g P) (hg : ∀ n, 0 ≤ g n) :
    ∃ κ : ℝ, ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ (δ * δ) * (N : ℝ)) →
      |(cumulative f N : ℝ) / (N : ℝ) - κ| ≤ 2 * δ + 3 * (P : ℝ) / N := by
  obtain ⟨κ, hκ₀, hκ₁, hcount⟩ := periodic_count_error hP hp hg
  refine ⟨κ, fun N hN δ hδ hδ₁ hmean => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo := (abs_le.mp (hcount ((1 - δ) * (N : ℝ))
    (mul_nonneg (sub_nonneg.mpr hδ₁) hN'.le))).1
  have hhi := (abs_le.mp (hcount ((1 + δ) * (N : ℝ)) (by positivity))).2
  obtain ⟨hcompareLo, hcompareHi⟩ := count_comparison hg N hδ hmean
  have hκerr : δ * (N : ℝ) * κ ≤ δ * (N : ℝ) :=
    mul_le_of_le_one_right (by positivity) hκ₁
  have herror : |(cumulative f N : ℝ) - (N : ℝ) * κ| ≤
      2 * δ * (N : ℝ) + 3 * (P : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← (mul_div_cancel_left₀ κ hN'.ne'), ← sub_div, abs_div, abs_of_pos hN']
  apply (div_le_iff₀ hN').2
  rwa [add_mul, div_mul_cancel₀ _ hN'.ne']

/-- Nonnegative shifts with small mean error from periodic normalized values
have an asymptotically linear cumulative count, with slope at most one. -/
theorem cumulative_converges {f : ℕ → ℝ} (_hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (ha : PeriodicApprox f) :
    ∃ κ : ℝ, κ ≤ 1 ∧ Tendsto
      (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ) := by
  classical
  have hc : CauchySeq (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 8) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    obtain ⟨P, g, hP, hp, hg, hmean⟩ := ha (δ * δ) (mul_pos hδ hδ)
    obtain ⟨κ, herr⟩ := normalized_count_error hP hp hg (f := f)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * (P : ℝ) / δ)
    have htail (N : ℕ) (hN : max 1 N₀ ≤ N) :
        |(cumulative f N : ℝ) / (N : ℝ) - κ| ≤ 3 * δ := by
      have hNpos : 0 < N := (le_max_left 1 N₀).trans hN
      have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hN0' : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_right 1 N₀).trans hN
      have hN' : 3 * (P : ℝ) / δ < N := hN₀.trans_le hN0'
      have hterm : 3 * (P : ℝ) / N ≤ δ := (div_le_iff₀ hNpos').2
        (by simpa [mul_comm] using ((div_lt_iff₀ hδ).1 hN').le)
      exact (herr N hNpos δ hδ hδ₁ (hmean N)).trans (by linarith)
    refine ⟨max 1 N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    apply (abs_sub_le _ κ _).trans_lt
    rw [abs_sub_comm κ]
    have hδε : δ ≤ ε / 8 := min_le_left _ _
    linarith [htail m hm, htail n hn]
  obtain ⟨κ, hκ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨κ, le_of_tendsto' hκ ?_, hκ⟩
  intro N
  have hcard : cumulative f N ≤ N := by
    unfold cumulative
    apply (Finset.card_filter_le ..).trans
    simp [Nat.card_Icc]
  exact (div_le_div_of_nonneg_right
    (by exact_mod_cast hcard : (cumulative f N : ℝ) ≤ N) (Nat.cast_nonneg N)).trans
      (div_self_le_one _)

end Erdos122
