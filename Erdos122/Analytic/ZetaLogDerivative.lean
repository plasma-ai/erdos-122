module

public import Erdos122.Analytic.DiskLogDerivative
public import PrimeNumberTheoremAnd.Erdos970.ZetaBounds

@[expose] public section

open Complex Filter Metric Set MeasureTheory
open scoped BigOperators Classical Topology

/-! The zeta logarithmic derivative on the right real axis and on disks at
high height. The Euler truncation and the residue estimate come from
`PrimeNumberTheoremAnd.Erdos970.ZetaBounds`. -/

namespace Erdos970

noncomputable def logDerivZeta (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s

private theorem zeta_logDeriv_near_one_norm :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ δ : ℝ, 0 < δ → δ < r → ‖-logDerivZeta (1 + (δ : ℂ)) - 1 / (δ : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
  have he : ∀ᶠ s : ℂ in 𝓝[≠] 1, ‖-logDerivZeta s - (s - 1)⁻¹‖ ≤ C := by
    filter_upwards [hC] with s hs
    simpa only [logDerivZeta, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
      Pi.one_apply, norm_one, mul_one, neg_div] using hs
  obtain ⟨r, hr, hlocal⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨r, hr, max C 0, le_max_right _ _, ?_⟩
  intro δ hδ hδr
  have hp : (1 : ℂ) + (δ : ℂ) ∈ ball (1 : ℂ) r ∩ ({1}ᶜ : Set ℂ) := by
    constructor
    · simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hδ] using hδr
    · simpa using hδ.ne'
  exact (by simpa [one_div] using hlocal hp :
    ‖-logDerivZeta (1 + (δ : ℂ)) - 1 / (δ : ℂ)‖ ≤ C).trans (le_max_left _ _)

/-- The pole contributes the reciprocal distance on the right real axis. -/
theorem uniform_bound_Z0 :
    ∃ δ0 > (0 : ℝ), ∃ C0 ≥ (0 : ℝ),
      ∀ δ : ℝ, 0 < δ → δ < δ0 → (-logDerivZeta (1 + (δ : ℂ))).re ≤ 1 / δ + C0 := by
  obtain ⟨r, hr, C, hC, hnear⟩ := zeta_logDeriv_near_one_norm
  refine ⟨r, hr, C, hC, ?_⟩
  intro δ hδ hδr
  have hb := hnear δ hδ hδr
  have hre := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hb)
  have hc : ((1 : ℂ) / (δ : ℂ)).re = 1 / δ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Complex.sub_re, hc] at hre
  linarith

/-- Removing the pole gives a bounded logarithmic derivative on the right real axis. -/
theorem Z0bound_const :
    ∃ C > (1 : ℝ), ∀ δ > (0 : ℝ), ‖-logDerivZeta (1 + (δ : ℂ)) - 1 / (δ : ℂ)‖ ≤ C := by
  obtain ⟨r, hr, C, hC, hnear⟩ := zeta_logDeriv_near_one_norm
  obtain ⟨B, hB, hright⟩ := triv_bound_zeta
  refine ⟨C + B + 2 / r + 2, by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hr], ?_⟩
  intro δ hδ
  by_cases hδr : δ < r
  · exact (hnear δ hδ hδr).trans (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hr])
  · have hz : ‖-logDerivZeta (1 + (δ : ℂ))‖ ≤ 1 / δ + B := by
      simpa [logDerivZeta, neg_div, Complex.ofReal_add, one_div] using
        hright (1 + δ) 0 (by linarith)
    have hi := one_div_le_one_div_of_le hr (le_of_not_gt hδr)
    have hn : ‖(1 : ℂ) / (δ : ℂ)‖ = 1 / δ := by simp [abs_of_pos hδ]
    have htri := norm_sub_le (-logDerivZeta (1 + (δ : ℂ))) ((1 : ℂ) / (δ : ℂ))
    rw [hn] at htri
    calc
      _  ≤ ‖-logDerivZeta (1 + (δ : ℂ))‖ + 1 / δ := htri
      _  ≤ C + B + 2 / r + 2 := by rw [show 2 / r = 2 * (1 / r) by ring]; linarith

open scoped ComplexOrder in
/-- On the real right half-line, the Mangoldt series has nonnegative terms. -/
theorem helper_norm_neg_logDeriv_eq_tsum_norm (σ : ℝ) (hσ : 1 < σ) :
    ‖-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ =
      ∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (σ : ℂ)‖ := by
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hσ' : 1 < (σ : ℂ).re := hσ
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hσ'
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ']
  change ‖∑' n, LSeries.term a (σ : ℂ) n‖ = _
  have hterm (n : ℕ) : 0 ≤ LSeries.term a (σ : ℂ) n := by
    apply LSeries.term_nonneg
    exact Complex.zero_le_real.mpr ArithmeticFunction.vonMangoldt_nonneg
  rw [← Complex.re_eq_norm.mpr (tsum_nonneg hterm), Complex.re_tsum hsum]
  apply tsum_congr
  intro n
  rw [Complex.re_eq_norm.mpr (hterm n)]
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn]

end Erdos970

namespace Erdos122

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def zetaReciprocalBound : ℝ :=
  1 + ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖

private lemma zetaReciprocalBound_ge_one : 1 ≤ zetaReciprocalBound :=
  le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)

private lemma zeta_reciprocal_norm {s : ℂ} (hs : s.re = 2) :
    ‖(riemannZeta s)⁻¹‖ ≤ zetaReciprocalBound := by
  have hs' : 1 < s.re := by rw [hs]; norm_num
  have hprod := LSeries_one_mul_Lseries_moebius hs'
  rw [LSeries_one_eq_riemannZeta hs'] at hprod
  rw [inv_eq_of_mul_eq_one_right hprod]
  have hμ := (LSeriesSummable_moebius_iff.mpr hs').norm
  have hbase := (LSeriesSummable_one_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).norm
  calc
    _  ≤ ∑' n, ‖LSeries.term (fun n : ℕ => ((μ n : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hμ
    _  ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (2 : ℂ) n‖ := by
      apply hμ.tsum_le_tsum _ hbase
      intro n
      simp only [LSeries.norm_term_eq, hs, Complex.re_ofNat, Pi.one_apply, norm_one]
      split_ifs
      · rfl
      · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg n.cast_nonneg _)
        rw [Complex.norm_intCast]
        exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
    _  ≤ zetaReciprocalBound := by unfold zetaReciprocalBound; linarith

private lemma zeta_norm_of_re_ge_half {s : ℂ} (hs : 1 / 2 ≤ s.re)
    (ht : 1 / 2 < |s.im|) : ‖riemannZeta s‖ ≤ 4 + 2 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hsn0 : s ≠ 0 := by intro h; simp [h] at hs0
  have hsn1 : s ≠ 1 := by intro h; norm_num [h] at ht
  let J : ℂ := ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
  have hJ := Erdos970.ZetaBnd_aux1b 1 (by omega) (t := s.im) hs0
  rw [s.re_add_im] at hJ
  have hJ' : ‖J‖ ≤ 2 := by
    have hJn : ‖J‖ ≤ 1 / s.re := by simpa [J] using hJ
    exact hJn.trans ((div_le_iff₀ hs0).mpr (by linarith))
  have hden : (1 / 2 : ℝ) ≤ ‖1 - s‖ := by
    have hi := Complex.abs_im_le_norm (1 - s)
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hi
    exact ht.le.trans hi
  have hp : ‖(-(1 : ℂ)) / (1 - s)‖ ≤ 2 := by
    rw [norm_div, norm_neg, norm_one]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hz : riemannZeta s = (1 + (-1) / (1 - s) + (-1) / 2) + s * J := by
    rw [← Erdos970.Zeta0EqZeta (N := 1) (by omega) hs0 hsn1]
    norm_num [Erdos970.riemannZeta0, J, Finset.sum_range_succ, zero_cpow hsn0]
  rw [hz]
  have hlead := norm_add_le ((1 : ℂ) + (-1) / (1 - s)) ((-1 : ℂ) / 2)
  have hfirst := norm_add_le (1 : ℂ) ((-1 : ℂ) / (1 - s))
  have htail : ‖s * J‖ ≤ 2 * ‖s‖ := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hJ' (norm_nonneg s)
  simp only [norm_div, norm_neg, norm_one, norm_ofNat] at hlead hfirst hp
  linarith [norm_add_le ((1 : ℂ) + (-1) / (1 - s) + (-1) / 2) (s * J)]

/-- The affine chart for the disk around `2 + it`. -/
noncomputable def zetaDiskPoint (t : ℝ) (z : ℂ) : ℂ :=
  2 + (t : ℂ) * Complex.I + (3 / 2 : ℂ) * z

/-- The Riemann zeta function in the disk chart, normalized at its center. -/
noncomputable def zetaDiskNormalized (t : ℝ) (z : ℂ) : ℂ :=
  riemannZeta (zetaDiskPoint t z) / riemannZeta (zetaDiskPoint t 0)

private lemma zeta_disk_center_ne_zero (t : ℝ) : riemannZeta (zetaDiskPoint t 0) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by norm_num [zetaDiskPoint])

private lemma zeta_disk_normalized_at_zero (t : ℝ) : zetaDiskNormalized t 0 = 1 :=
  div_self (zeta_disk_center_ne_zero t)

private lemma zeta_disk_point_bounds {t : ℝ} (ht : 2 < |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 / 2 ≤ (zetaDiskPoint t z).re ∧ 1 / 2 < |(zetaDiskPoint t z).im| ∧
      ‖zetaDiskPoint t z‖ ≤ |t| + 4 := by
  have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  have him := (Complex.abs_im_le_norm z).trans hz
  refine ⟨?_, ?_, ?_⟩
  · norm_num [zetaDiskPoint, Complex.mul_re]
    linarith
  · have hi : (zetaDiskPoint t z).im = t + (3 / 2 : ℝ) * z.im := by
      norm_num [zetaDiskPoint, Complex.mul_im]
    have hj : |(3 / 2 : ℝ) * z.im| ≤ 3 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    have ha := abs_add_le (t + (3 / 2 : ℝ) * z.im) (-(3 / 2 : ℝ) * z.im)
    rw [neg_mul, add_neg_cancel_right, abs_neg] at ha
    rw [hi]
    linarith
  · have h1 := norm_add_le ((2 : ℂ) + (t : ℂ) * Complex.I) ((3 / 2 : ℂ) * z)
    have h2 := norm_add_le (2 : ℂ) ((t : ℂ) * Complex.I)
    norm_num [norm_mul] at h1 h2
    unfold zetaDiskPoint
    linarith

private lemma zeta_disk_analytic {t : ℝ} (ht : 2 < |t|) :
    ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (zetaDiskNormalized t) z := by
  intro z hz
  have hb := (zeta_disk_point_bounds ht (z := z) (by simpa using hz)).2.1
  have hs : zetaDiskPoint t z ≠ 1 := by intro h; norm_num [h] at hb
  have ha : Differentiable ℂ (zetaDiskPoint t) := by unfold zetaDiskPoint; fun_prop
  exact ((analyticOn_riemannZeta _ hs).comp (ha.analyticAt z)).div_const

private noncomputable def zetaDiskBudget (t : ℝ) : ℝ :=
  4 * zetaReciprocalBound * (|t| + 4)

private lemma zeta_disk_budget_gt_one (t : ℝ) : 1 < zetaDiskBudget t := by
  have h := zetaReciprocalBound_ge_one
  unfold zetaDiskBudget
  nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.mpr h) (abs_nonneg t)]

private lemma zeta_disk_norm {t : ℝ} (ht : 2 < |t|) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖zetaDiskNormalized t z‖ ≤ zetaDiskBudget t := by
  obtain ⟨hre, him, hnorm⟩ := zeta_disk_point_bounds ht hz
  have hzeta := zeta_norm_of_re_ge_half hre him
  have hi := zeta_reciprocal_norm (s := zetaDiskPoint t 0) (by simp [zetaDiskPoint])
  have hb : 0 ≤ zetaReciprocalBound := zero_le_one.trans zetaReciprocalBound_ge_one
  unfold zetaDiskNormalized zetaDiskBudget
  rw [div_eq_mul_inv, norm_mul]
  calc
    _  ≤ (4 * (|t| + 4)) * zetaReciprocalBound :=
      mul_le_mul (by linarith) hi (norm_nonneg _) (by positivity)
    _  = _ := by ring

private noncomputable def zetaDiskLogScale : ℝ :=
  1 + Real.log (8 * zetaReciprocalBound) / Real.log 2

private lemma zeta_disk_log_scale_pos : 0 < zetaDiskLogScale := by
  have h := zetaReciprocalBound_ge_one
  unfold zetaDiskLogScale
  positivity [Real.log_pos (show 1 < 8 * zetaReciprocalBound by linarith)]

private lemma zeta_disk_log_budget (t : ℝ) :
    Real.log (zetaDiskBudget t) ≤ zetaDiskLogScale * Real.log (|t| + 2) := by
  have h := zetaReciprocalBound_ge_one
  have h8 : 1 < 8 * zetaReciprocalBound := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hheight : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hmul := mul_le_mul_of_nonneg_left hheight
    (div_nonneg (Real.log_nonneg h8.le) hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hmul
  have hb : zetaDiskBudget t ≤ (8 * zetaReciprocalBound) * (|t| + 2) := by
    unfold zetaDiskBudget
    nlinarith [mul_nonneg (show 0 ≤ zetaReciprocalBound by linarith) (abs_nonneg t)]
  calc
    _  ≤ Real.log ((8 * zetaReciprocalBound) * (|t| + 2)) :=
      Real.log_le_log (zero_lt_one.trans (zeta_disk_budget_gt_one t)) hb
    _  = Real.log (8 * zetaReciprocalBound) + Real.log (|t| + 2) :=
      Real.log_mul (zero_lt_one.trans h8).ne' (by positivity)
    _  ≤ _ := by unfold zetaDiskLogScale; linarith

/-- The normalized zeta zeros in the closed disk of radius `7/8`. -/
noncomputable def zetaDiskZeros (t : ℝ) : Set ℂ :=
  Erdos970.zerosetKfR (7 / 8) (by norm_num) (zetaDiskNormalized t)

lemma zetaDiskZeros_finite (t : ℝ) (ht : 2 < |t|) : (zetaDiskZeros t).Finite :=
  Erdos970.lem_Contra_finiteKR (7 / 8) (by norm_num) (by norm_num) (zetaDiskNormalized t)
    (zeta_disk_analytic ht)
    ⟨0, by simp, by rw [zeta_disk_normalized_at_zero]; exact one_ne_zero⟩

lemma zeta_disk_zero_eq_zero {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaDiskZeros t) :
    riemannZeta (zetaDiskPoint t ρ) = 0 := by
  have hz : zetaDiskNormalized t ρ = 0 := hρ.2
  exact (div_eq_zero_iff.mp hz).resolve_right (zeta_disk_center_ne_zero t)

lemma zeta_disk_zero_re_lt_one {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaDiskZeros t) :
    (zetaDiskPoint t ρ).re < 1 := by
  by_contra! hr
  exact riemannZeta_ne_zero_of_one_le_re hr (zeta_disk_zero_eq_zero hρ)

lemma zeta_disk_zero_dist_le {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ zetaDiskZeros t) :
    ‖zetaDiskPoint t ρ - ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 21 / 16 := by
  have hr : ‖ρ‖ ≤ 7 / 8 := by simpa using hρ.1
  rw [zetaDiskPoint, add_sub_cancel_left, norm_mul]
  norm_num
  linarith

private lemma zeta_disk_factors (t : ℝ) (ht : 2 < |t|) :
    ∃ g : ℂ → ℂ → ℂ, ∀ ρ ∈ zetaDiskZeros t,
      AnalyticAt ℂ (g ρ) ρ ∧ g ρ ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ,
          zetaDiskNormalized t w = (w - ρ) ^ (analyticOrderAt (zetaDiskNormalized t) ρ).toNat *
            g ρ w := by
  have hg (ρ : ℂ) : ∃ g : ℂ → ℂ, ρ ∈ zetaDiskZeros t →
      AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
        ∀ᶠ w in 𝓝 ρ,
          zetaDiskNormalized t w = (w - ρ) ^ (analyticOrderAt (zetaDiskNormalized t) ρ).toNat *
            g w := by
    by_cases hρ : ρ ∈ zetaDiskZeros t
    · obtain ⟨g, hg, hgn, heq⟩ := Erdos970.lem_analytic_zero_factor (15 / 16) (7 / 8)
        (by norm_num) (by norm_num) (by norm_num) (zetaDiskNormalized t)
        (zeta_disk_analytic ht) (by rw [zeta_disk_normalized_at_zero]; exact one_ne_zero) ρ hρ
      exact ⟨g, fun _ => ⟨hg, hgn, heq⟩⟩
    · exact ⟨fun _ => 1, fun h => (hρ h).elim⟩
  exact ⟨fun ρ => Classical.choose (hg ρ), fun ρ hρ => Classical.choose_spec (hg ρ) hρ⟩

private lemma zeta_disk_normalized_logDeriv {t : ℝ} (ht : 2 < |t|) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hn : riemannZeta (zetaDiskPoint t z) ≠ 0) :
    deriv (zetaDiskNormalized t) z / zetaDiskNormalized t z =
      (3 / 2 : ℂ) * (deriv riemannZeta (zetaDiskPoint t z) / riemannZeta (zetaDiskPoint t z)) := by
  have him := (zeta_disk_point_bounds ht hz).2.1
  have hs : zetaDiskPoint t z ≠ 1 := by
    intro h
    norm_num [h] at him
  have ha : HasDerivAt (zetaDiskPoint t) (3 / 2 : ℂ) z :=
    (hasDerivAt_const_mul (3 / 2 : ℂ)).const_add ((2 : ℂ) + (t : ℂ) * Complex.I)
  have hd := (((differentiableAt_riemannZeta hs).hasDerivAt.comp z ha).div_const
    (riemannZeta (zetaDiskPoint t 0))).deriv
  change deriv (zetaDiskNormalized t) z = _ at hd
  rw [hd]
  change _ / (riemannZeta (zetaDiskPoint t z) / riemannZeta (zetaDiskPoint t 0)) = _
  field_simp [hn, zeta_disk_center_ne_zero t]

private noncomputable def zetaDiskDerivativeFactor : ℝ :=
  16 * (4 / 5 : ℝ) ^ 2 / ((4 / 5 : ℝ) - 3 / 4) ^ 3 +
    1 / (((15 / 16 : ℝ) ^ 2 / (7 / 8) - 7 / 8) * Real.log ((15 / 16 : ℝ) / (7 / 8)))

private lemma zeta_disk_derivative_factor_pos : 0 < zetaDiskDerivativeFactor := by
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < (15 / 16) / (7 / 8))
  unfold zetaDiskDerivativeFactor
  positivity

/-- At high height the logarithmic derivative is a finite sum over nearby
zeros with error bounded by a constant times the logarithm of the height. -/
theorem zeta_logDeriv_disk :
    ∃ C > (0 : ℝ), ∀ (t σ : ℝ) (ht : 2 < |t|), 7 / 8 ≤ σ → σ ≤ 2 →
      riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) -
        ∑ ρ ∈ (zetaDiskZeros_finite t ht).toFinset,
          ((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) /
            ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ)‖ ≤
        C * Real.log (|t| + 2) := by
  refine ⟨(2 / 3) * zetaDiskDerivativeFactor * zetaDiskLogScale,
    by positivity [zeta_disk_derivative_factor_pos, zeta_disk_log_scale_pos], ?_⟩
  intro t σ ht hσ0 hσ2 hζ
  let z : ℂ := (((2 / 3 : ℝ) * (σ - 2) : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 3 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : zetaDiskPoint t z = (σ : ℂ) + (t : ℂ) * Complex.I := by
    unfold zetaDiskPoint
    dsimp [z]
    push_cast
    ring
  have hfn : zetaDiskNormalized t z ≠ 0 :=
    div_ne_zero (hp.symm ▸ hζ) (zeta_disk_center_ne_zero t)
  have hz' : z ∈ closedBall (0 : ℂ) (3 / 4 : ℝ) \ zetaDiskZeros t :=
    ⟨by simpa using hz, fun h => hfn h.2⟩
  obtain ⟨g, hg⟩ := zeta_disk_factors t ht
  have hb (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (15 / 16 : ℝ)) :
      ‖zetaDiskNormalized t w‖ ≤ zetaDiskBudget t := by
    apply zeta_disk_norm ht
    have hw' : ‖w‖ ≤ 15 / 16 := by simpa using hw
    linarith
  have hc := Erdos970.final_ineq1 (h_σ := g) (zetaDiskBudget t) (zeta_disk_budget_gt_one t)
    (3 / 4) (4 / 5) (15 / 16) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (zetaDiskNormalized t) (zeta_disk_analytic ht) (zeta_disk_normalized_at_zero t)
    (zetaDiskZeros_finite t ht) hg hb z hz'
  change ‖deriv (zetaDiskNormalized t) z / zetaDiskNormalized t z -
    ∑ ρ ∈ (zetaDiskZeros_finite t ht).toFinset,
      ((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) / (z - ρ)‖ ≤
    zetaDiskDerivativeFactor * Real.log (zetaDiskBudget t) at hc
  rw [zeta_disk_normalized_logDeriv ht (hz.trans (by norm_num)) (hp.symm ▸ hζ), hp] at hc
  have hterm (ρ : ℂ) :
      ((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) / (z - ρ) =
        (3 / 2 : ℂ) * (((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) /
          ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ)) := by
    have hdiff : (σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ = (3 / 2 : ℂ) * (z - ρ) := by
      rw [← hp]
      unfold zetaDiskPoint
      ring
    rw [hdiff, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num)]
  simp only [hterm] at hc
  rw [← Finset.mul_sum, ← mul_sub, norm_mul, show ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) by norm_num] at hc
  have hlog := mul_le_mul_of_nonneg_left (zeta_disk_log_budget t) zeta_disk_derivative_factor_pos.le
  have hbound := mul_le_mul_of_nonneg_left (hc.trans hlog) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← mul_assoc, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_mul] at hbound
  simpa only [mul_assoc] using hbound

/-- The nearby zeros have total multiplicity bounded by a constant times the logarithm
of the height. -/
theorem zeta_disk_zero_count :
    ∃ C > (0 : ℝ), ∀ (t : ℝ) (ht : 2 < |t|),
      (∑ ρ ∈ (zetaDiskZeros_finite t ht).toFinset,
        ((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℝ)) ≤ C * Real.log (|t| + 2) := by
  let c : ℝ := 1 / Real.log ((15 / 16 : ℝ) / (7 / 8))
  have hc : 0 < c := one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨c * zetaDiskLogScale, mul_pos hc zeta_disk_log_scale_pos, ?_⟩
  intro t ht
  obtain ⟨g, hg⟩ := zeta_disk_factors t ht
  have h := Erdos970.lem_sum_m_rho_bound (zetaDiskBudget t) (15 / 16) (7 / 8)
    (zeta_disk_budget_gt_one t) (by norm_num) (by norm_num) (by norm_num)
    (zetaDiskNormalized t) (zeta_disk_analytic ht)
    (by rw [zeta_disk_normalized_at_zero]; exact one_ne_zero) (zeta_disk_normalized_at_zero t)
    (zetaDiskZeros_finite t ht) g (fun _ hz => zeta_disk_norm ht (hz.trans (by norm_num))) hg
  change _ ≤ c * Real.log (zetaDiskBudget t) at h
  calc
    _  ≤ c * Real.log (zetaDiskBudget t) := h
    _  ≤ c * (zetaDiskLogScale * Real.log (|t| + 2)) :=
      mul_le_mul_of_nonneg_left (zeta_disk_log_budget t) hc.le
    _  = _ := by ring

private lemma zeta_disk_term_re_nonneg {t σ : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρ : ρ ∈ zetaDiskZeros t) :
    0 ≤ (((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) /
      ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ)).re := by
  have hd := zeta_disk_zero_re_lt_one hρ
  have hr : 0 ≤ ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    linarith
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hr) (Complex.normSq_nonneg _)

private lemma zeta_logDeriv_disk_re :
    ∃ C > (0 : ℝ), ∀ (t σ : ℝ) (ht : 2 < |t|), 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        C * Real.log (|t| + 2) -
          ∑ ρ ∈ (zetaDiskZeros_finite t ht).toFinset,
            (((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) /
              ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ)).re := by
  obtain ⟨C, hC, hb⟩ := zeta_logDeriv_disk
  refine ⟨C, hC, ?_⟩
  intro t σ ht hσ hσ2
  have hζ := riemannZeta_ne_zero_of_one_lt_re
    (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simpa using hσ)
  have h := hb t σ ht (by linarith) hσ2 hζ
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re, Complex.re_sum] at hr
  rw [neg_div, Complex.neg_re]
  linarith

/-- Every zero in the disk contributes a nonnegative real term to the
logarithmic derivative to the right of the line `Re s = 1`. -/
theorem zeta_neg_logDeriv_re_le :
    ∃ C > (0 : ℝ), ∀ t σ : ℝ, 2 < |t| → 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤ C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hb⟩ := zeta_logDeriv_disk_re
  refine ⟨C, hC, ?_⟩
  intro t σ ht hσ hσ2
  apply (hb t σ ht hσ hσ2).trans
  exact sub_le_self _ (Finset.sum_nonneg fun ρ hρ =>
    zeta_disk_term_re_nonneg hσ ((zetaDiskZeros_finite t ht).mem_toFinset.mp hρ))

/-- Retaining the contribution from a specified zero in the disk gives an
upper bound for the negative real logarithmic derivative. -/
theorem zeta_neg_logDeriv_re_le_of_disk_zero :
    ∃ C > (0 : ℝ), ∀ (t σ : ℝ) (w : ℂ), 2 < |t| → 1 < σ → σ ≤ 2 →
      ‖w - ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 21 / 16 → riemannZeta w = 0 →
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        C * Real.log (|t| + 2) - (((σ : ℂ) + (t : ℂ) * Complex.I - w)⁻¹).re := by
  obtain ⟨C, hC, hb⟩ := zeta_logDeriv_disk_re
  refine ⟨C, hC, ?_⟩
  intro t σ w ht hσ hσ2 hw hzero
  let ρ := (2 / 3 : ℂ) * (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have hpoint : zetaDiskPoint t ρ = w := by
    dsimp [zetaDiskPoint, ρ]
    ring
  have hρ : ρ ∈ zetaDiskZeros t := by
    constructor
    · have hn : ‖ρ‖ ≤ 7 / 8 := by
        dsimp [ρ]
        rw [norm_mul, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
        linarith
      simpa using hn
    · simp only [zetaDiskNormalized, hpoint, hzero, zero_div]
  have hfn : zetaDiskNormalized t 0 ≠ 0 := by
    rw [zeta_disk_normalized_at_zero]
    exact one_ne_zero
  have hfinite := Erdos970.lem_m_rho_is_nat (15 / 16) (7 / 8) (by norm_num) (by norm_num)
    (zetaDiskNormalized t) (zeta_disk_analytic ht) hfn (by norm_num) ρ hρ
  have hm := Erdos970.lem_m_rho_ge_1 (15 / 16) (7 / 8) (by norm_num) (by norm_num)
    (zetaDiskNormalized t) (zeta_disk_analytic ht) hfn (by norm_num) ρ hρ
  have hm' : 1 ≤ (analyticOrderAt (zetaDiskNormalized t) ρ).toNat := by
    simpa using ENat.toNat_le_toNat hm hfinite
  have hwr : w.re < 1 := by simpa only [hpoint] using zeta_disk_zero_re_lt_one hρ
  have hrec : 0 ≤ (((σ : ℂ) + (t : ℂ) * Complex.I - w)⁻¹).re := by
    rw [Complex.inv_re]
    apply div_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    linarith
  have hsel :
      (((σ : ℂ) + (t : ℂ) * Complex.I - w)⁻¹).re ≤
        (((analyticOrderAt (zetaDiskNormalized t) ρ).toNat : ℂ) /
          ((σ : ℂ) + (t : ℂ) * Complex.I - zetaDiskPoint t ρ)).re := by
    rw [hpoint, div_eq_mul_inv, Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact le_mul_of_one_le_left hrec (by exact_mod_cast hm')
  refine (hb t σ ht hσ hσ2).trans (sub_le_sub_left (hsel.trans ?_) _)
  exact Finset.single_le_sum
    (fun ρ hρ => zeta_disk_term_re_nonneg hσ ((zetaDiskZeros_finite t ht).mem_toFinset.mp hρ))
    ((zetaDiskZeros_finite t ht).mem_toFinset.mpr hρ)

/-- A zero on the same horizontal line contributes its full reciprocal distance. -/
theorem zeta_neg_logDeriv_re_le_of_zero :
    ∃ C > (0 : ℝ), ∀ t σ β : ℝ, 2 < |t| → 1 < σ → σ ≤ 2 → 3 / 4 ≤ β → β ≤ 1 →
      riemannZeta ((β : ℂ) + (t : ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) /
          riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
        C * Real.log (|t| + 2) - 1 / (σ - β) := by
  obtain ⟨C, hC, hb⟩ := zeta_neg_logDeriv_re_le_of_disk_zero
  refine ⟨C, hC, ?_⟩
  intro t σ β ht hσ hσ2 hβ hβ1 hzero
  let w := (β : ℂ) + (t : ℂ) * Complex.I
  have hw : ‖w - ((2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 21 / 16 := by
    have hdiff : w - ((2 : ℂ) + (t : ℂ) * Complex.I) = ((β - 2 : ℝ) : ℂ) := by
      dsimp [w]
      push_cast
      ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := hb t σ w ht hσ hσ2 hw hzero
  have hd : (σ : ℂ) + (t : ℂ) * Complex.I - w = ((σ - β : ℝ) : ℂ) := by
    dsimp [w]
    push_cast
    ring
  rwa [hd, ← Complex.ofReal_inv, Complex.ofReal_re, ← one_div] at hh

end Erdos122

namespace Erdos970

/-- The logarithmic derivative at the doubled height, in the coordinates
used by the Dirichlet-character positivity argument. -/
theorem lem_Z2bound :
    ∃ C > (1 : ℝ), ∀ t : ℝ, 2 < |t| →
      ∀ δ : ℝ, 0 < δ ∧ δ < 1 →
        (-logDerivZeta (1 + (δ : ℂ) + 2 * (t : ℂ) * Complex.I)).re ≤
          C * Real.log (|t| + 2) := by
  obtain ⟨C, hC, hb⟩ := Erdos122.zeta_neg_logDeriv_re_le
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro t ht δ hδ
  have ht' : 2 < |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hz := hb (2 * t) (1 + δ) ht' (by linarith [hδ.1]) (by linarith [hδ.2])
  have hp : ((1 + δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I =
      1 + (δ : ℂ) + 2 * (t : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hp] at hz
  have hl : Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
    calc
      _  ≤ Real.log ((|t| + 2) ^ 2) := by
        apply Real.log_le_log (by positivity)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [abs_nonneg t, sq_nonneg |t|]
      _  = _ := by rw [Real.log_pow]; norm_num
  have hlog := Real.log_pos (show 1 < |t| + 2 by linarith [abs_nonneg t])
  simp only [logDerivZeta, ← neg_div]
  exact hz.trans ((mul_le_mul_of_nonneg_left hl hC.le).trans (by linarith))

end Erdos970
