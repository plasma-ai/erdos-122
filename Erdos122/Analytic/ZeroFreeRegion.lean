module

public import Erdos122.Analytic.ZetaLogDerivative
public import PrimeNumberTheoremAnd.Erdos970.MediumPNT

/-!
# The classical zero-free strip for zeta

The nonnegative trigonometric polynomial `3 + 4 cos θ + cos (2θ)` relates
three values of the logarithmic derivative. Evaluating at a height where
zeta has a zero supplies a negative term that forces the zero away from
the line `Re s = 1`.
-/

@[expose] public section

namespace Erdos122

open Complex ArithmeticFunction

private lemma zeta_mangoldt_term_re (σ t : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (LSeries.term (fun m => (vonMangoldt m : ℂ)) ((σ : ℂ) + (t : ℂ) * I) n).re =
      vonMangoldt n * Real.exp (-(Real.log n * σ)) * Real.cos (Real.log n * t) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log (n := n)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
    mul_neg, Real.cos_neg]
  ring

private lemma zeta_logDeriv_trig (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)).re +
      (-deriv riemannZeta ((σ : ℂ) + (2 * t : ℝ) * I) /
        riemannZeta ((σ : ℂ) + (2 * t : ℝ) * I)).re := by
  let s (u : ℝ) : ℂ := (σ : ℂ) + (u : ℂ) * I
  let a (u : ℝ) (n : ℕ) : ℂ := LSeries.term (fun m => (vonMangoldt m : ℂ)) (s u) n
  have hs (u : ℝ) : 1 < (s u).re := by simpa [s, Complex.add_re] using hσ
  have hsum (u : ℝ) : Summable fun n => (a u n).re :=
    Complex.reCLM.summable (LSeriesSummable_vonMangoldt (hs u))
  have hseries (u : ℝ) : (-deriv riemannZeta (s u) / riemannZeta (s u)).re =
      ∑' n, (a u n).re := by
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div (hs u)]
    exact Complex.re_tsum (LSeriesSummable_vonMangoldt (hs u))
  have hzero : s 0 = (σ : ℂ) := by simp [s]
  have hseries0 : (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re =
      ∑' n, (a 0 n).re := by simpa only [hzero] using hseries 0
  change 0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
    4 * (-deriv riemannZeta (s t) / riemannZeta (s t)).re +
    (-deriv riemannZeta (s (2 * t)) / riemannZeta (s (2 * t))).re
  rw [hseries0, hseries t, hseries (2 * t), ← tsum_mul_left, ← tsum_mul_left,
    ← ((hsum 0).mul_left 3).tsum_add ((hsum t).mul_left 4),
    ← (((hsum 0).mul_left 3).add ((hsum t).mul_left 4)).tsum_add (hsum (2 * t))]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · simp [a, hn]
  simp only [a, s, zeta_mangoldt_term_re _ _ n hn, mul_zero, Real.cos_zero, mul_one]
  rw [show Real.log n * (2 * t) = 2 * (Real.log n * t) by ring, Real.cos_two_mul]
  let v := vonMangoldt n * Real.exp (-(Real.log n * σ))
  let x := Real.cos (Real.log n * t)
  change 0 ≤ 3 * v + 4 * (v * x) + v * (2 * x ^ 2 - 1)
  have heq : 3 * v + 4 * (v * x) + v * (2 * x ^ 2 - 1) = v * (2 * (1 + x) ^ 2) := by ring
  rw [heq]
  exact mul_nonneg (mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le) (by positivity)


/-- A zero-free strip of logarithmic width at heights of absolute value above two. -/
theorem zeta_high_zero_free : ∃ c : ℝ, 0 < c ∧ ∀ t β : ℝ, 2 < |t| →
    1 - c / Real.log (|t| + 2) ≤ β →
    riemannZeta ((β : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨C, hC, hselected⟩ := zeta_neg_logDeriv_re_le_of_zero
  obtain ⟨C₂, hC₂, hdouble⟩ := Erdos970.lem_Z2bound
  obtain ⟨δ₀, hδ₀, Z, hZ, hpole⟩ := Erdos970.uniform_bound_Z0
  let D := 3 * Z + 4 * C + C₂ + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let b := min (1 / (10 * D)) (min (1 / 10) (δ₀ / 2))
  have hb : 0 < b := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hbD : b ≤ 1 / (10 * D) := min_le_left ..
  have hb₁ : b ≤ 1 / 10 := (min_le_right ..).trans (min_le_left ..)
  have hb₀ : b ≤ δ₀ / 2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨b / 4, by positivity, ?_⟩
  intro t β ht hβ hzero
  let H := Real.log (|t| + 2)
  have hH₁ : 1 < H := Erdos970.logt_gt_one (by linarith)
  have hH : 0 < H := zero_lt_one.trans hH₁
  let δ := b / H
  have hδ : 0 < δ := div_pos hb hH
  have hδb : δ ≤ b := (div_le_iff₀ hH).mpr (by nlinarith)
  have hδ₁ : δ < 1 := by linarith
  have hδ₀' : δ < δ₀ := by linarith
  have hβ₁ : β < 1 := by
    by_contra! hβ₁
    exact riemannZeta_ne_zero_of_one_le_re (by simpa using hβ₁) hzero
  let ε := 1 - β
  have hε : 0 ≤ ε := sub_nonneg.mpr hβ₁.le
  have hεu : ε ≤ δ / 4 := by
    change 1 - (b / 4) / H ≤ β at hβ
    have heq : (b / 4) / H = δ / 4 := by dsimp [δ]; ring
    rw [heq] at hβ
    change 1 - β ≤ δ / 4
    linarith
  have hβ₀ : 3 / 4 ≤ β := by dsimp [ε] at hεu; linarith
  have htrig := zeta_logDeriv_trig (1 + δ) t (by linarith)
  have e₁ : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + (δ : ℂ) := by push_cast; rfl
  have e₂ : (((1 + δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
      1 + (δ : ℂ) + 2 * (t : ℂ) * I := by rw [e₁]; push_cast; ring
  have hdifference : 1 + δ - β = δ + ε := by dsimp [ε]; ring
  let s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
  let s₁ : ℂ := s₀ + (t : ℂ) * I
  let s₂ : ℂ := s₀ + ((2 * t : ℝ) : ℂ) * I
  have hcentral : (-deriv riemannZeta s₀ / riemannZeta s₀).re ≤ 1 / δ + Z := by
    dsimp [s₀]
    rw [e₁, neg_div]
    exact hpole δ hδ hδ₀'
  have hs : (-deriv riemannZeta s₁ / riemannZeta s₁).re ≤ C * H - 1 / (δ + ε) := by
    rw [← hdifference]
    exact hselected t (1 + δ) β ht (by linarith) (by linarith) hβ₀ hβ₁.le hzero
  have h₂ : (-deriv riemannZeta s₂ / riemannZeta s₂).re ≤ C₂ * H := by
    dsimp [s₂, s₀, H]
    rw [e₂, neg_div]
    exact hdouble t ht δ ⟨hδ, hδ₁⟩
  change 0 ≤ 3 * (-deriv riemannZeta s₀ / riemannZeta s₀).re +
    4 * (-deriv riemannZeta s₁ / riemannZeta s₁).re +
    (-deriv riemannZeta s₂ / riemannZeta s₂).re at htrig
  have hcost : 3 * Z + 4 * (C * H) + C₂ * H ≤ D * H := by
    dsimp [D]
    nlinarith [mul_nonneg hZ (show 0 ≤ H - 1 by linarith)]
  have hpositive : 0 ≤ 3 / δ + D * H - 4 / (δ + ε) := by
    have hweight := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hcentral (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4))) h₂
    calc
      0 ≤ 3 * (1 / δ + Z) + 4 * (C * H - 1 / (δ + ε)) + C₂ * H := htrig.trans hweight
      _ = 3 / δ + (3 * Z + 4 * (C * H) + C₂ * H) - 4 / (δ + ε) := by ring
      _ ≤ _ := by linarith only [hcost]
  have hδe : 0 < δ + ε := by positivity
  have hmain : 16 / (5 * δ) ≤ 4 / (δ + ε) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 5 * δ) hδe).mpr
    linarith
  have hbudget : D * H ≤ 1 / (10 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 10 * δ)).mpr
    calc
      D * H * (10 * δ) = b * (10 * D) := by
        dsimp [δ]
        field_simp
      _ ≤ 1 := (le_div_iff₀ (by positivity : 0 < 10 * D)).mp hbD
  have hnegative : 3 / δ + D * H - 4 / (δ + ε) < 0 := by
    calc
      _ ≤ 3 / δ + 1 / (10 * δ) - 16 / (5 * δ) := by linarith only [hmain, hbudget]
      _ = -(1 / (10 * δ)) := by
        field_simp
        ring
      _ < 0 := neg_neg_of_pos (by positivity)
  exact (not_lt_of_ge hpositive) hnegative

/-- A single positive width works at all heights. -/
theorem zeta_classical_zero_free : ∃ c : ℝ, 0 < c ∧ ∀ t β : ℝ,
    1 - c / Real.log (|t| + 2) ≤ β →
    riemannZeta ((β : ℂ) + (t : ℂ) * I) ≠ 0 := by
  obtain ⟨a, ha, hlarge⟩ := zeta_high_zero_free
  obtain ⟨σ, hσ, hsmall⟩ := Erdos970.ZetaNoZerosInBox 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := min a ((1 - σ) * Real.log 2)
  refine ⟨c, lt_min ha (mul_pos (sub_pos.mpr hσ) hlog), ?_⟩
  intro t β hβ
  let H := Real.log (|t| + 2)
  have hHlog : Real.log 2 ≤ H := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hH : 0 < H := hlog.trans_le hHlog
  by_cases ht : 2 < |t|
  · apply hlarge t β ht
    have hc := div_le_div_of_nonneg_right (min_le_left a ((1 - σ) * Real.log 2)) hH.le
    linarith
  · apply hsmall t (le_of_not_gt ht) β
    have hc : c / H ≤ 1 - σ := by
      apply (div_le_iff₀ hH).mpr
      exact (min_le_right a _).trans (mul_le_mul_of_nonneg_left hHlog (by linarith))
    linarith

private lemma zeta_log_height_le {x u : ℝ} (hx : 3 ≤ x) (hu : |u| ≤ x + 2) :
    Real.log (|u| + 2) ≤ 2 * Real.log x := by
  have h : |u| + 2 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 3)]
  have h' := Real.log_le_log (by linarith [abs_nonneg u] : 0 < |u| + 2) h
  simpa only [Real.log_pow, Nat.cast_ofNat] using h'

/-- The strip of logarithmic width and the quadratic logarithmic derivative
bound supply the zeta input for the Apache contour proof. -/
theorem classical_zeta_analytic_input : Erdos970.LogDerivZetaBoundedAndHoloGenProp 1 2 := by
  classical
  obtain ⟨c, hc, hzero⟩ := zeta_classical_zero_free
  obtain ⟨E, hE, happrox⟩ := zeta_logDeriv_disk
  obtain ⟨K, hK, hcount⟩ := zeta_disk_zero_count
  obtain ⟨B, hB, hright⟩ := Erdos970.triv_bound_zeta
  let A := min (c / 4) (min (Real.log 3 / 8) (1 / 2))
  let C := 8 * K / c + 2 * E + 1 + B
  have hA : 0 < A := lt_min (by positivity)
    (lt_min (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity) (by norm_num))
  have hAc : A ≤ c / 4 := min_le_left ..
  have hA₃ : A ≤ Real.log 3 / 8 := (min_le_right ..).trans (min_le_left ..)
  have hA₁ : A ≤ 1 / 2 := (min_le_right ..).trans (min_le_right ..)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨A, C, hC, ⟨hA, hA₁⟩, ?_, ?_⟩
  · intro σ t ht hσ
    let L := Real.log |t|
    let H := Real.log (|t| + 2)
    have hL₁ : 1 < L := Erdos970.logt_gt_one ht.le
    have hL : 0 < L := zero_lt_one.trans hL₁
    have hH : 0 < H := Real.log_pos (by linarith [abs_nonneg t])
    have hHL : H ≤ 2 * L := zeta_log_height_le ht.le (by linarith)
    have hσ' : 1 - A / L ≤ σ := by simpa only [Set.mem_Ici, Real.rpow_one] using hσ
    have hL₂ : 1 ≤ L ^ 2 := by nlinarith
    rw [Real.rpow_two]
    by_cases hσ₂ : σ ≤ 2
    · have ht₂ : 2 < |t| := by linarith
      have hσlow : 7 / 8 ≤ σ := by
        have h₃ : Real.log 3 ≤ L := Real.log_le_log (by norm_num) ht.le
        have hadiv : A / L ≤ 1 / 8 := by
          apply (div_le_iff₀ hL).mpr
          linarith
        linarith
      have hn : riemannZeta ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
        apply hzero t σ
        have hadd : A / L ≤ c / H := by
          apply (div_le_div_iff₀ hL hH).mpr
          nlinarith [mul_le_mul_of_nonneg_left hHL hA.le,
            mul_le_mul_of_nonneg_right hAc hL.le]
        linarith
      let s : ℂ := (σ : ℂ) + (t : ℂ) * I
      let S := (zetaDiskZeros_finite t ht₂).toFinset
      let m (ρ : ℂ) := (analyticOrderAt (zetaDiskNormalized t) ρ).toNat
      let f (ρ : ℂ) : ℂ := (m ρ : ℂ) / (s - zetaDiskPoint t ρ)
      have habs : ∀ ρ ∈ S, ‖f ρ‖ ≤ (4 * L / c) * (m ρ : ℝ) := by
        intro ρ hρ
        have hmem := (zetaDiskZeros_finite t ht₂).mem_toFinset.mp hρ
        let w := zetaDiskPoint t ρ
        have hw : riemannZeta w = 0 := zeta_disk_zero_eq_zero hmem
        have hdist := zeta_disk_zero_dist_le hmem
        have him : |w.im - t| ≤ (21 / 16 : ℝ) := by
          calc
            _ = |(w - ((2 : ℂ) + (t : ℂ) * I)).im| := by simp [Complex.sub_im]
            _ ≤ _ := (Complex.abs_im_le_norm _).trans hdist
        have hwH : Real.log (|w.im| + 2) ≤ 2 * L := by
          apply zeta_log_height_le ht.le
          have ha := abs_add_le (w.im - t) t
          rw [sub_add_cancel] at ha
          linarith
        have hwHpos : 0 < Real.log (|w.im| + 2) := Real.log_pos (by linarith [abs_nonneg w.im])
        have hwre : w.re < 1 - c / Real.log (|w.im| + 2) := by
          by_contra! h
          exact hzero w.im w.re h (by rw [Complex.re_add_im]; exact hw)
        have hgap : c / (4 * L) ≤ ‖s - w‖ := by
          have hg : c / (2 * L) ≤ c / Real.log (|w.im| + 2) :=
            div_le_div_of_nonneg_left hc.le hwHpos hwH
          have hA' : A / L ≤ c / (4 * L) := by
            have hd := div_le_div_of_nonneg_right hAc hL.le
            have he : c / 4 / L = c / (4 * L) := by ring
            exact hd.trans_eq he
          have he : c / (2 * L) = 2 * (c / (4 * L)) := by ring
          rw [he] at hg
          have hre : c / (4 * L) ≤ (s - w).re := by
            simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
              Complex.ofReal_im, neg_zero, add_zero]
            linarith
          exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        calc
          ‖f ρ‖ = (m ρ : ℝ) / ‖s - w‖ := by simp [f, w]
          _ ≤ (m ρ : ℝ) / (c / (4 * L)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hgap
          _ = (4 * L / c) * (m ρ : ℝ) := by field_simp
      have hsumbound : ‖∑ ρ ∈ S, f ρ‖ ≤ 8 * K / c * L ^ 2 := by
        calc
          _ ≤ ∑ ρ ∈ S, ‖f ρ‖ := norm_sum_le _ _
          _ ≤ ∑ ρ ∈ S, (4 * L / c) * (m ρ : ℝ) := Finset.sum_le_sum habs
          _ = (4 * L / c) * ∑ ρ ∈ S, (m ρ : ℝ) := (Finset.mul_sum ..).symm
          _ ≤ (4 * L / c) * (K * H) := mul_le_mul_of_nonneg_left (hcount t ht₂) (by positivity)
          _ ≤ (4 * L / c) * (K * (2 * L)) := by gcongr
          _ = 8 * K / c * L ^ 2 := by ring
      have herr : ‖deriv riemannZeta s / riemannZeta s - ∑ ρ ∈ S, f ρ‖ ≤ E * H :=
        happrox t σ ht₂ hσlow hσ₂ hn
      calc
        ‖deriv riemannZeta s / riemannZeta s‖ ≤ _ := norm_le_insert' _ (∑ ρ ∈ S, f ρ)
        _ ≤ 8 * K / c * L ^ 2 + E * H := add_le_add hsumbound herr
        _ ≤ C * L ^ 2 := by
          have he' : E * H ≤ 2 * E * L ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hHL hE.le
            nlinarith [mul_nonneg hE.le (show 0 ≤ L ^ 2 - L by nlinarith)]
          dsimp [C]
          nlinarith [mul_nonneg hB (sq_nonneg L)]
    · have hσ₂' : 2 < σ := lt_of_not_ge hσ₂
      have hb := hright σ t (by linarith)
      simp only [neg_div, norm_neg] at hb
      have hinv : (σ - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      refine hb.trans ((add_le_add hinv (le_refl B)).trans ?_)
      have hC' : 1 + B ≤ C := by
        dsimp [C]
        linarith [div_pos (by positivity : 0 < 8 * K) hc]
      exact hC'.trans (le_mul_of_one_le_right hC.le hL₂)
  · intro T hT
    apply Erdos970.LogDerivZetaHoloOn (Set.notMem_sdiff_of_mem (by simp : (1 : ℂ) ∈ ({1} : Set ℂ)))
    intro s hs
    obtain ⟨hre, him⟩ := Complex.mem_reProdIm.mp hs.1
    rw [← Complex.re_add_im s]
    apply hzero s.im s.re
    let L := Real.log T
    let H := Real.log (|s.im| + 2)
    have hL : 0 < L := zero_lt_one.trans (Erdos970.logt_gt_one hT)
    have hH : 0 < H := Real.log_pos (by linarith [abs_nonneg s.im])
    have him' : |s.im| ≤ T := abs_le.mpr him
    have hHL : H ≤ 2 * L := zeta_log_height_le hT (by linarith)
    have hadd : A / L ≤ c / H := by
      apply (div_le_div_iff₀ hL hH).mpr
      nlinarith [mul_le_mul_of_nonneg_left hHL hA.le,
        mul_le_mul_of_nonneg_right hAc hL.le]
    have hre' : 1 - A / L ≤ s.re := by simpa only [Real.rpow_one] using hre.1
    linarith

end Erdos122
