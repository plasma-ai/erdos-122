module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.JensenFormula

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic

/-! Finite zero sums and logarithmic derivatives on disks. -/

@[expose] public section

namespace Erdos970

open Complex Filter MeromorphicOn Metric Set
open scoped BigOperators ComplexConjugate Topology

/-- The zeros in the closed disk of radius `R` about the origin. -/
def zerosetKfR (R : ℝ) (_hR : 0 < R) (f : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ closedBall 0 R ∧ f z = 0}

lemma lem_Contra_finiteKR (R : ℝ) (hR : 0 < R) (hR' : R < 1) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h_exists_nonzero : ∃ z ∈ ball 0 1, f z ≠ 0) : (zerosetKfR R hR f).Finite := by
  obtain ⟨z, hz, hz'⟩ := h_exists_nonzero
  have hc := hf.preimage_zero_mem_codiscreteWithin hz' (ball_subset_closedBall hz)
    (isConnected_closedBall (by norm_num))
  have hf' := (isCompact_closedBall (0 : ℂ) R).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (closedBall_subset_closedBall hR'.le) hc)
  change (closedBall (0 : ℂ) R ∩ f ⁻¹' {0}).Finite
  simpa only [Set.sdiff_eq, Set.preimage_compl, compl_compl] using hf'

private lemma disk_order_finite {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (h0 : f 0 ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall 0 1) : analyticOrderAt f z ≠ ⊤ := by
  have hcenter : (0 : ℂ) ∈ closedBall 0 1 := by simp
  apply hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 1).isPreconnected
    hcenter hz
  simp [(hf 0 hcenter).analyticOrderAt_eq_zero.mpr h0]

lemma lem_m_rho_is_nat (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (f : ℂ → ℂ) (h_f_analytic : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h_f_nonzero_at_zero : f 0 ≠ 0) (hR_lt_1 : R < 1)
    (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 hR1_pos f) : analyticOrderAt f ρ ≠ ⊤ :=
  disk_order_finite h_f_analytic h_f_nonzero_at_zero
    (closedBall_subset_closedBall (hR1_lt_R.trans hR_lt_1).le _h_rho_in_KfR1.1)

lemma lem_m_rho_ge_1 (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (f : ℂ → ℂ) (h_f_analytic : AnalyticOnNhd ℂ f (closedBall 0 1))
    (_h_f_nonzero_at_zero : f 0 ≠ 0) (hR_lt_1 : R < 1)
    (ρ : ℂ) (_h_rho_in_KfR1 : ρ ∈ zerosetKfR R1 hR1_pos f) : analyticOrderAt f ρ ≥ 1 := by
  have ha := h_f_analytic ρ
    (closedBall_subset_closedBall (hR1_lt_R.trans hR_lt_1).le _h_rho_in_KfR1.1)
  exact Order.one_le_iff_ne_zero.mpr (ha.analyticOrderAt_ne_zero.mpr _h_rho_in_KfR1.2)

lemma lem_analytic_zero_factor (R R1 : ℝ) (hR1_pos : 0 < R1) (hR1_lt_R : R1 < R)
    (hR_lt_1 : R < 1) (f : ℂ → ℂ) (h_f_analytic : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h_f_nonzero_at_zero : f 0 ≠ 0) (σ : ℂ) (hσ : σ ∈ zerosetKfR R1 hR1_pos f) :
    ∃ h_σ, AnalyticAt ℂ h_σ σ ∧ h_σ σ ≠ 0 ∧
      ∀ᶠ z in 𝓝 σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * h_σ z := by
  have ha := h_f_analytic σ (closedBall_subset_closedBall (hR1_lt_R.trans hR_lt_1).le hσ.1)
  have ho := lem_m_rho_is_nat R R1 hR1_pos hR1_lt_R f h_f_analytic h_f_nonzero_at_zero hR_lt_1 σ hσ
  simpa [analyticOrderNatAt, Filter.EventuallyEq, smul_eq_mul] using ha.analyticOrderAt_ne_top.mp ho

private lemma disk_divisor_eq {f : ℂ → ℂ} {R : ℝ} (hR : R ≤ 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (h0 : f 0 ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall 0 R) :
    divisor f (closedBall 0 R) z = ↑(analyticOrderAt f z).toNat := by
  have hs : closedBall (0 : ℂ) R ⊆ closedBall 0 1 := closedBall_subset_closedBall hR
  rw [(hf.mono hs).divisor_apply hz, ← ENat.natCast_toNat (disk_order_finite hf h0 (hs hz))]
  simp

/-- Jensen's inequality for the sum of the multiplicities of the disk zeros. -/
lemma lem_sum_m_rho_bound (B R R1 : ℝ) (hB : 1 < B) (hR1_pos : 0 < R1)
    (hR1_lt_R : R1 < R) (hR_lt_1 : R < 1) (f : ℂ → ℂ)
    (h_f_analytic : AnalyticOnNhd ℂ f (closedBall 0 1)) (h_f_nonzero_at_zero : f 0 ≠ 0)
    (hf0_eq_one : f 0 = 1) (h_finite_zeros : (zerosetKfR R1 hR1_pos f).Finite)
    (_h_σ : ℂ → ℂ → ℂ) (hf_le_B : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (_h_σ_spec : ∀ σ ∈ zerosetKfR R1 hR1_pos f, AnalyticAt ℂ (_h_σ σ) σ ∧
      _h_σ σ σ ≠ 0 ∧ ∀ᶠ z in 𝓝 σ, f z = (z - σ) ^ (analyticOrderAt f σ).toNat * _h_σ σ z) :
    ∑ ρ ∈ h_finite_zeros.toFinset, ((analyticOrderAt f ρ).toNat : ℝ) ≤
      1 / Real.log (R / R1) * Real.log B := by
  classical
  have hR := hR1_pos.trans hR1_lt_R
  have ha : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by
    rw [abs_of_pos hR]
    exact h_f_analytic.mono (closedBall_subset_closedBall hR_lt_1.le)
  have h := ha.sum_divisor_le (r := R1) (R := R)
    (by simpa [abs_of_pos hR1_pos] using hR1_pos)
    (by simpa [abs_of_pos hR1_pos, abs_of_pos hR] using hR1_lt_R) hB.le
    h_f_nonzero_at_zero (fun z hz => hf_le_B z (by
      simpa [abs_of_pos hR, mem_sphere_zero_iff_norm] using (mem_sphere_zero_iff_norm.mp hz).le))
  rw [abs_of_pos hR1_pos, hf0_eq_one, norm_one, div_one] at h
  rw [finsum_eq_sum_of_support_subset _ (s := h_finite_zeros.toFinset)] at h
  · rw [Int.cast_sum] at h
    have hs : (∑ z ∈ h_finite_zeros.toFinset, (divisor f (closedBall 0 R1) z : ℝ)) =
        ∑ z ∈ h_finite_zeros.toFinset, ((analyticOrderAt f z).toNat : ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := h_finite_zeros.mem_toFinset.mp hz
      rw [disk_divisor_eq (hR1_lt_R.trans hR_lt_1).le h_f_analytic h_f_nonzero_at_zero hz'.1]
      norm_cast
    rw [hs] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  · intro z hz
    apply h_finite_zeros.mem_toFinset.mpr
    have hz' : z ∈ closedBall (0 : ℂ) R1 := by
      by_contra hnot
      exact hz (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
    refine ⟨hz', ?_⟩
    by_contra hnot
    have ha := h_f_analytic z (closedBall_subset_closedBall (hR1_lt_R.trans hR_lt_1).le hz')
    exact hz (by rw [disk_divisor_eq (hR1_lt_R.trans hR_lt_1).le h_f_analytic
      h_f_nonzero_at_zero hz', ha.analyticOrderAt_eq_zero.mpr hnot]; simp)

private lemma disk_logDeriv_bound {g : ℂ → ℂ} {r1 r B : ℝ}
    (hr1 : 0 < r1) (hr : r1 < r) (hB : 1 < B)
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (hgne : ∀ w ∈ ball 0 r, g w ≠ 0)
    (hg0 : 1 ≤ ‖g 0‖) (hgb : ∀ w ∈ ball 0 r, ‖g w‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ r1) :
    ‖logDeriv g z‖ ≤ 16 * r ^ 2 / (r - r1) ^ 3 * Real.log B := by
  have hr0 := hr1.trans hr
  have hlog := Real.log_pos hB
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr0
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 r) := by
    unfold logDeriv
    exact (hg.differentiableOn.deriv isOpen_ball).div hg.differentiableOn hgne
  obtain ⟨H, hH0, hH⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hHd : DifferentiableOn ℂ H (ball 0 r) := fun w hw =>
    (hH w hw).differentiableAt.differentiableWithinAt
  have hconst (w : ℂ) (hw : w ∈ ball 0 r) : g w * Complex.exp (-H w) = g 0 := by
    have hderiv (v : ℂ) (hv : v ∈ ball 0 r) :
        HasDerivAt (fun x => g x * Complex.exp (-H x)) 0 v := by
      have hc : deriv g v * Complex.exp (-H v) +
          g v * (Complex.exp (-H v) * (-logDeriv g v)) = 0 := by
        rw [logDeriv_apply]
        field_simp [hgne v hv]
        ring
      simpa only [Function.comp_apply, Pi.neg_apply, hc] using
        (hg v hv).differentiableAt.hasDerivAt.fun_mul
        ((Complex.hasDerivAt_exp (-H v)).comp v (hH v hv).neg)
    have hs := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℂ) (f := fun x => g x * Complex.exp (-H x))
      (fun v hv => (hderiv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => by
        rw [(hderiv v hv).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (isOpen_ball.uniqueDiffWithinAt hv)]
        simp) hw h0
    simpa [hH0] using hs
  have hRe : MapsTo H (ball 0 r) {w : ℂ | w.re ≤ Real.log B} := by
    intro w hw
    have hgn : 0 < ‖g w‖ := norm_pos_iff.mpr (hgne w hw)
    have hnorm := congrArg norm (hconst w hw)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_neg] at hnorm
    simp only [Set.mem_ofPred_eq]
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    have hp : Real.exp (H w).re ≤ ‖g w‖ := by
      rw [← div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _)] at hnorm
      rw [hnorm]
      exact le_mul_of_one_le_left (Real.exp_pos _).le hg0
    exact hp.trans (hgb w hw)
  let a := (r1 + r) / 2
  let d := (r - r1) / 2
  have ha₁ : r1 < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hgrowth (w : ℂ) (hw : ‖w‖ ≤ a) :
      ‖H w‖ ≤ 2 * Real.log B * a / (r - a) := by
    refine (Complex.borelCaratheodory_zero (Real.log_pos hB) hHd hRe hr0
      (mem_ball_zero_iff.mpr (hw.trans_lt har)) hH0).trans ?_
    have ha0 := hr1.trans ha₁
    gcongr
  have hwball : ball z d ⊆ ball 0 r := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    have hbound := norm_add_le (w - z) z
    rw [sub_add_cancel] at hbound
    rw [mem_ball, dist_eq_norm] at hw
    dsimp [d] at hw
    linarith
  have hmaps : MapsTo H (ball z d)
      (closedBall (H z) (4 * Real.log B * a / (r - a))) := by
    intro w hw
    have hwa : ‖w‖ ≤ a := by
      have hbound := norm_add_le (w - z) z
      rw [sub_add_cancel] at hbound
      rw [mem_ball, dist_eq_norm] at hw
      dsimp [a, d] at *
      linarith
    have ht := norm_sub_le (H w) (H z)
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖H w‖ + ‖H z‖ := ht
      _ ≤ 2 * Real.log B * a / (r - a) + 2 * Real.log B * a / (r - a) :=
        add_le_add (hgrowth w hwa) (hgrowth z (hz.trans ha₁.le))
      _ = _ := by ring
  have hc := Complex.norm_deriv_le_div_of_mapsTo_ball (hHd.mono hwball) hmaps hd0
  rw [(hH z (mem_ball_zero_iff.mpr (hz.trans_lt hr))).deriv] at hc
  refine hc.trans ?_
  have hgap : 0 < r - r1 := sub_pos.mpr hr
  have hgap' : r - a = (r - r1) / 2 := by dsimp [a]; ring
  rw [hgap']
  dsimp [d]
  have hle : a * (r - r1) ≤ r ^ 2 := by
    calc
      a * (r - r1) ≤ r * r := mul_le_mul har.le (by linarith) hgap.le hr0.le
      _ = r ^ 2 := by ring
  have he : 4 * Real.log B * a / ((r - r1) / 2) / ((r - r1) / 2) =
      (16 * (a * (r - r1)) / (r - r1) ^ 3) * Real.log B := by
    field_simp
    ring
  rw [he]
  gcongr

private lemma canonical_num_norm_ge {R R1 : ℝ} (hR1 : 0 < R1) (hR : R1 < R)
    {ρ z : ℂ} (hρ : ‖ρ‖ ≤ R1) (hz : ‖z‖ ≤ R) :
    R ^ 2 - R1 * R ≤ ‖(R : ℂ) ^ 2 - conj ρ * z‖ := by
  have hR0 := hR1.trans hR
  calc
    R ^ 2 - R1 * R ≤ ‖(R : ℂ) ^ 2‖ - ‖conj ρ * z‖ := by
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0,
        norm_mul, Complex.norm_conj]
      gcongr
    _ ≤ _ := norm_sub_norm_le _ _

private lemma canonical_factor_logDeriv {R R1 : ℝ} (hR1 : 0 < R1) (hR : R1 < R)
    {ρ z : ℂ} (hρ : ‖ρ‖ ≤ R1) (hz : ‖z‖ ≤ R) (hne : z ≠ ρ) :
    logDeriv (canonicalFactor R ρ) z =
      -conj ρ / ((R : ℂ) ^ 2 - conj ρ * z) - 1 / (z - ρ) := by
  have hR0 := hR1.trans hR
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hnum : (R : ℂ) ^ 2 - conj ρ * z ≠ 0 := by
    rw [← norm_ne_zero_iff]
    exact ne_of_gt ((show 0 < R ^ 2 - R1 * R by nlinarith).trans_le
      (canonical_num_norm_ge hR1 hR hρ hz))
  let num := fun w : ℂ => (R : ℂ) ^ 2 - conj ρ * w
  let den := fun w : ℂ => (R : ℂ) * (w - ρ)
  change logDeriv (num / den) z = _
  have hden : den z ≠ 0 := mul_ne_zero hRc (sub_ne_zero.mpr hne)
  rw [logDeriv_div z (show num z ≠ 0 from hnum) hden (by unfold num; fun_prop)
    (by unfold den; fun_prop)]
  unfold num den
  rw [logDeriv_const_mul z (R : ℂ) hRc]
  have hn : HasDerivAt (fun w : ℂ => (R : ℂ) ^ 2 - conj ρ * w) (-conj ρ) z :=
    (hasDerivAt_const_mul (conj ρ)).const_sub _
  have hd : HasDerivAt (fun w : ℂ => w - ρ) 1 z := (hasDerivAt_id z).sub_const _
  simp only [logDeriv_apply, hn.deriv, hd.deriv]

private lemma canonical_term_bound {R R1 : ℝ} (hR1 : 0 < R1) (hR : R1 < R)
    {ρ z : ℂ} (hρ : ‖ρ‖ ≤ R1) (hz : ‖z‖ ≤ R1) :
    ‖conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)‖ ≤ 1 / (R ^ 2 / R1 - R1) := by
  have hdiff : 0 < R ^ 2 - R1 ^ 2 := by nlinarith
  have hbound : R ^ 2 - R1 ^ 2 ≤ ‖(R : ℂ) ^ 2 - conj ρ * z‖ := by
    calc
      _ ≤ ‖(R : ℂ) ^ 2‖ - ‖conj ρ * z‖ := by
        simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR1.trans hR),
          norm_mul, Complex.norm_conj, sq R1]
        gcongr
      _ ≤ _ := norm_sub_norm_le _ _
  rw [norm_div, Complex.norm_conj]
  calc
    ‖ρ‖ / ‖(R : ℂ) ^ 2 - conj ρ * z‖ ≤ R1 / (R ^ 2 - R1 ^ 2) := by gcongr
    _ = 1 / (R ^ 2 / R1 - R1) := by
      have he : R ^ 2 / R1 - R1 = (R ^ 2 - R1 ^ 2) / R1 := by
        rw [sub_div]
        field_simp
      rw [he, one_div_div]

private lemma canonical_factor_norm_ge_one_at_zero {R : ℝ} (hR : 0 < R)
    {ρ : ℂ} (hρ : ‖ρ‖ < R) (hρ0 : ρ ≠ 0) : 1 ≤ ‖canonicalFactor R ρ 0‖ := by
  rw [canonicalFactor_apply]
  simp only [mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR, norm_neg]
  rw [le_div_iff₀ (mul_pos hR (norm_pos_iff.mpr hρ0)), one_mul, sq]
  gcongr

private lemma canonical_factor_order {R : ℝ} {ρ z : ℂ} (hρ : ρ ∈ ball 0 R)
    (hz : z ∈ closedBall 0 R) (m : ℕ) :
    meromorphicOrderAt (fun w => canonicalFactor R ρ w ^ m) z =
      if z = ρ then ((-(m : ℤ) : ℤ) : WithTop ℤ) else 0 := by
  change meromorphicOrderAt (canonicalFactor R ρ ^ m) z = _
  rw [meromorphicOrderAt_pow (meromorphic_canonicalFactor R ρ z)]
  by_cases h : z = ρ
  · subst z
    rw [meromorphicOrderAt_canonicalFactor hρ, ite_eq_left rfl]
    change ((m : ℤ) : WithTop ℤ) * ((-1 : ℤ) : WithTop ℤ) = ((-(m : ℤ) : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_mul, mul_neg_one]
  · have ha := analyticOnNhd_canonicalFactor R ρ z (by simpa using h)
    have ho := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (canonicalFactor_ne_zero hρ hz h)
    simp [h, ho]

/-- Remove the zeros in the smaller disk and bound the remaining logarithmic derivative. -/
theorem final_ineq1 {h_σ : ℂ → ℂ → ℂ} (B : ℝ) (hB : 1 < B) (r1 r R R1 : ℝ)
    (hr1pos : 0 < r1) (hr1_lt_r : r1 < r) (hr_lt_R1 : r < R1) (hR1_lt_R : R1 < R)
    (hR : R < 1) (f : ℂ → ℂ) (h_f_analytic : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h_f_zero : f 0 = 1)
    (h_finite_zeros : (zerosetKfR R1 (hr1pos.trans (hr1_lt_r.trans hr_lt_R1)) f).Finite)
    (h_σ_spec : ∀ σ ∈ zerosetKfR R1 (hr1pos.trans (hr1_lt_r.trans hr_lt_R1)) f,
      AnalyticAt ℂ (h_σ σ) σ ∧ h_σ σ σ ≠ 0 ∧
        ∀ᶠ w in 𝓝 σ, f w = (w - σ) ^ (analyticOrderAt f σ).toNat * h_σ σ w)
    (h_f_bounded : ∀ w ∈ closedBall (0 : ℂ) R, ‖f w‖ ≤ B) (z : ℂ) :
    z ∈ closedBall 0 r1 \ zerosetKfR R1 (hr1pos.trans (hr1_lt_r.trans hr_lt_R1)) f →
    ‖deriv f z / f z - ∑ ρ ∈ h_finite_zeros.toFinset,
        (analyticOrderAt f ρ).toNat / (z - ρ)‖ ≤
      (16 * r ^ 2 / (r - r1) ^ 3 +
        1 / ((R ^ 2 / R1 - R1) * Real.log (R / R1))) * Real.log B := by
  classical
  intro hz
  have hr := hr1pos.trans hr1_lt_r
  have hR1pos := hr.trans hr_lt_R1
  have hRpos := hR1pos.trans hR1_lt_R
  have h0 : f 0 ≠ 0 := by simp [h_f_zero]
  -- Multiply by the canonical factors for the selected zeros and fill the removable singularities.
  let S := h_finite_zeros.toFinset
  let m := fun ρ : ℂ => (analyticOrderAt f ρ).toNat
  let P := fun w : ℂ => ∏ ρ ∈ S, canonicalFactor R ρ w ^ m ρ
  let F := fun w : ℂ => f w * P w
  let g := toMeromorphicNFOn F (closedBall 0 R)
  have hf := h_f_analytic.mono (closedBall_subset_closedBall hR.le :
    closedBall (0 : ℂ) R ⊆ closedBall 0 1)
  have hmem (ρ : ℂ) (hρ : ρ ∈ S) := h_finite_zeros.mem_toFinset.mp hρ
  have hsmall (ρ : ℂ) (hρ : ρ ∈ S) : ρ ∈ ball 0 R :=
    closedBall_subset_ball hR1_lt_R (hmem ρ hρ).1
  have hPmer (w : ℂ) : MeromorphicAt P w := by
    change MeromorphicAt (fun x : ℂ => ∏ ρ ∈ S, canonicalFactor R ρ x ^ m ρ) w
    exact MeromorphicAt.fun_prod fun ρ _ => (meromorphic_canonicalFactor R ρ w).pow _
  have hF : MeromorphicOn F (closedBall 0 R) := fun w hw =>
    (hf w hw).meromorphicAt.fun_mul (hPmer w)
  -- Each canonical factor has order −1 at its selected zero and order zero elsewhere.
  have hPorder (w : ℂ) (hw : w ∈ closedBall 0 R) : meromorphicOrderAt P w =
      if w ∈ S then ((-(m w : ℤ) : ℤ) : WithTop ℤ) else 0 := by
    unfold P
    rw [meromorphicOrderAt_fun_prod (s := S) (f := fun ρ x => canonicalFactor R ρ x ^ m ρ)
      (fun ρ _ => (meromorphic_canonicalFactor R ρ w).pow (m ρ))]
    calc
      _ = ∑ ρ ∈ S, if w = ρ then ((-(m ρ : ℤ) : ℤ) : WithTop ℤ) else 0 :=
        Finset.sum_congr rfl fun ρ hρ => canonical_factor_order (hsmall ρ hρ) hw (m ρ)
      _ = _ := by simp
  have hforder (w : ℂ) (hw : w ∈ closedBall 0 R) :
      meromorphicOrderAt f w = ((m w : ℤ) : WithTop ℤ) := by
    rw [(hf w hw).meromorphicOrderAt_eq,
      ← ENat.natCast_toNat (disk_order_finite h_f_analytic h0 (closedBall_subset_closedBall hR.le hw))]
    simp [m]
  have horder (w : ℂ) (hw : w ∈ closedBall 0 R) : meromorphicOrderAt g w =
      if w ∈ S then 0 else ((m w : ℤ) : WithTop ℤ) := by
    rw [show g = toMeromorphicNFOn F (closedBall 0 R) from rfl,
      meromorphicOrderAt_toMeromorphicNFOn hF hw]
    change meromorphicOrderAt (f * P) w = _
    rw [meromorphicOrderAt_mul (hf w hw).meromorphicAt (hPmer w), hforder w hw, hPorder w hw]
    split_ifs <;> simp
  have hNF : MeromorphicNFOn g (closedBall 0 R) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro w hw
    apply (hNF hw).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [horder w hw]
    split_ifs
    · exact le_rfl
    · exact_mod_cast (Int.natCast_nonneg (m w))
  have hg_nonzero (w : ℂ) (hw : w ∈ ball 0 r) : g w ≠ 0 := by
    have hwR := (ball_subset_closedBall hw : w ∈ closedBall (0 : ℂ) r)
    have hw' := closedBall_subset_closedBall (hr_lt_R1.trans hR1_lt_R).le hwR
    apply (hNF hw').meromorphicOrderAt_eq_zero_iff.mp
    rw [horder w hw']
    split_ifs with hs
    · rfl
    · have hfne : f w ≠ 0 := fun hn => hs (h_finite_zeros.mem_toFinset.mpr
        ⟨closedBall_subset_closedBall hr_lt_R1.le hwR, hn⟩)
      simp [m, (hf w hw').analyticOrderAt_eq_zero.mpr hfne]
  have hc_ne (w : ℂ) (hw : w ∈ closedBall 0 R) (hws : w ∉ S) (ρ : ℂ) (hρ : ρ ∈ S) :
      canonicalFactor R ρ w ≠ 0 :=
    canonicalFactor_ne_zero (hsmall ρ hρ) hw (fun he => hws (he ▸ hρ))
  have hc_analytic (w : ℂ) (hws : w ∉ S) (ρ : ℂ) (hρ : ρ ∈ S) :
      AnalyticAt ℂ (canonicalFactor R ρ) w :=
    analyticOnNhd_canonicalFactor R ρ w (by simpa using (fun h : w = ρ => hws (h ▸ hρ)))
  have hP_analytic (w : ℂ) (hws : w ∉ S) : AnalyticAt ℂ P w := by
    unfold P
    exact S.analyticAt_fun_prod (f := fun ρ x => canonicalFactor R ρ x ^ m ρ)
      fun ρ hρ => (hc_analytic w hws ρ hρ).pow _
  have hlocal (w : ℂ) (hw : w ∈ closedBall 0 R) (hws : w ∉ S) :
      g =ᶠ[𝓝 w] F :=
    (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hF hw).trans
      (Filter.EventuallyEq.of_eq (toMeromorphicNFAt_eq_self.mpr
        ((hf w hw).fun_mul (hP_analytic w hws)).meromorphicNFAt))
  -- The product has boundary norm one, so the remainder inherits the bound on the outer circle.
  have hboundary (w : ℂ) (hw : w ∈ sphere 0 R) : ‖g w‖ ≤ B := by
    have hw' := sphere_subset_closedBall hw
    have hws : w ∉ S := fun hs =>
      (mem_ball_zero_iff.mp (hsmall w hs)).ne (mem_sphere_zero_iff_norm.mp hw)
    rw [(hlocal w hw' hws).eq_of_nhds]
    change ‖f w * P w‖ ≤ B
    rw [norm_mul]
    have hp : ‖P w‖ = 1 := by
      unfold P
      rw [norm_prod]
      exact Finset.prod_eq_one (fun ρ hρ => by
        rw [norm_pow, norm_canonicalFactor_eval_circle_eq_one (hsmall ρ hρ) hw, one_pow])
    simpa [hp] using h_f_bounded w hw'
  have hgb (w : ℂ) (hw : w ∈ ball 0 r) : ‖g w‖ ≤ B := by
    have hg' : DiffContOnCl ℂ g (ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hRpos.ne']
      exact hg.differentiableOn
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg' ?_ ?_
    · simpa [frontier_ball _ hRpos.ne'] using hboundary
    · rw [closure_ball _ hRpos.ne']
      exact closedBall_subset_closedBall (hr_lt_R1.trans hR1_lt_R).le (ball_subset_closedBall hw)
  have hg0 : 1 ≤ ‖g 0‖ := by
    have hn : (0 : ℂ) ∉ S := fun hs => h0 (hmem 0 hs).2
    rw [(hlocal 0 (mem_closedBall_self hRpos.le) hn).eq_of_nhds]
    change 1 ≤ ‖f 0 * P 0‖
    rw [h_f_zero, one_mul]
    unfold P
    rw [norm_prod]
    apply Finset.one_le_prod₀
    intro ρ hρ
    rw [norm_pow]
    apply one_le_pow₀
    exact canonical_factor_norm_ge_one_at_zero hRpos (mem_ball_zero_iff.mp (hsmall ρ hρ))
      (fun he => hn (he ▸ hρ))
  have hzn : ‖z‖ ≤ r1 := mem_closedBall_zero_iff.mp hz.1
  have hzR := closedBall_subset_closedBall
    ((hr1_lt_r.trans hr_lt_R1).trans hR1_lt_R).le hz.1
  have hzs : z ∉ S := fun hs => hz.2 (hmem z hs)
  have hzF : f z ≠ 0 := fun hn => hz.2
    ⟨closedBall_subset_closedBall (hr1_lt_r.trans hr_lt_R1).le hz.1, hn⟩
  have hlogg := disk_logDeriv_bound hr1pos hr1_lt_r hB
    (hg.mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (hr_lt_R1.trans hR1_lt_R).le))) hg_nonzero hg0 hgb hzn
  have hlogP : logDeriv g z = logDeriv f z + ∑ ρ ∈ S, (m ρ : ℂ) *
      logDeriv (canonicalFactor R ρ) z := by
    have hPne : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun ρ hρ => pow_ne_zero _ (hc_ne z hzR hzs ρ hρ))
    rw [(logDeriv_congr_nhds (hlocal z hzR hzs)).eq_of_nhds]
    change logDeriv (f * P) z = _
    rw [logDeriv_mul z hzF hPne (hf z hzR).differentiableAt (hP_analytic z hzs).differentiableAt]
    congr 1
    unfold P
    rw [logDeriv_fun_prod (s := S) (f := fun ρ w => canonicalFactor R ρ w ^ m ρ)
      (fun ρ hρ => pow_ne_zero _ (hc_ne z hzR hzs ρ hρ))
      (fun ρ hρ => ((hc_analytic z hzs ρ hρ).pow _).differentiableAt)]
    exact Finset.sum_congr rfl fun ρ hρ =>
      logDeriv_fun_pow (hc_analytic z hzs ρ hρ).differentiableAt _
  -- The linear numerators of the canonical factors contribute a bounded correction.
  let correction := fun ρ : ℂ => (m ρ : ℂ) * (conj ρ / ((R : ℂ) ^ 2 - conj ρ * z))
  have hsplit : (∑ ρ ∈ S, (m ρ : ℂ) * logDeriv (canonicalFactor R ρ) z) =
      -(∑ ρ ∈ S, correction ρ) - ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [canonical_factor_logDeriv hR1pos hR1_lt_R (mem_closedBall_zero_iff.mp (hmem ρ hρ).1)
      (mem_closedBall_zero_iff.mp hzR) (fun he => hzs (he ▸ hρ))]
    unfold correction
    ring
  have heq : deriv f z / f z - (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ)) =
      logDeriv g z + ∑ ρ ∈ S, correction ρ := by
    rw [hlogP, hsplit, logDeriv_apply]
    ring
  have hcount := lem_sum_m_rho_bound B R R1 hB hR1pos hR1_lt_R hR f h_f_analytic h0
    h_f_zero h_finite_zeros h_σ (fun w hw => h_f_bounded w (mem_closedBall_zero_iff.mpr hw))
    h_σ_spec
  have hD : 0 < R ^ 2 / R1 - R1 := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ hR1pos]
    nlinarith
  have hsum : ‖∑ ρ ∈ S, correction ρ‖ ≤
      (1 / Real.log (R / R1) * Real.log B) * (1 / (R ^ 2 / R1 - R1)) := by
    calc
      _ ≤ ∑ ρ ∈ S, ‖correction ρ‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ S, (m ρ : ℝ) * (1 / (R ^ 2 / R1 - R1)) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        rw [show correction ρ = (m ρ : ℂ) * (conj ρ / ((R : ℂ) ^ 2 - conj ρ * z)) from rfl,
          norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (canonical_term_bound hR1pos hR1_lt_R
          (mem_closedBall_zero_iff.mp (hmem ρ hρ).1)
          (hzn.trans (hr1_lt_r.trans hr_lt_R1).le)) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ S, (m ρ : ℝ)) * (1 / (R ^ 2 / R1 - R1)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
  change ‖deriv f z / f z - (∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ))‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖logDeriv g z‖ + ‖∑ ρ ∈ S, correction ρ‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add hlogg hsum).trans_eq (by
      rw [← one_div_mul_one_div, add_mul]
      ring)

end Erdos970
