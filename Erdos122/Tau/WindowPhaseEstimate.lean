module

public import Erdos122.Tau.WindowPhaseBasic
public import Erdos122.Tau.HighArc
public import Erdos122.Tau.LowArcScale
public import Erdos122.Tau.DyadicBounds
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp

/-!
# Integrated comparison at the divisor window scale
-/

@[expose] public section

namespace Erdos122.Tau

open Finset Filter MeasureTheory
open scoped BigOperators Topology

private noncomputable abbrev logSize (Y : ℕ) : ℝ := Real.log (Y : ℝ)
private noncomputable abbrev ell (Y : ℕ) : ℝ := Real.log (logSize Y)

private theorem tendsto_logSize : Tendsto logSize atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_ell : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_logSize

private theorem eventually_log_le_mul_rpow {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ b * x ^ s := by
  filter_upwards [(isLittleO_log_rpow_atTop hs).def hb, eventually_ge_atTop (1 : ℝ)]
    with x hx hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) s)] using hx

private theorem eventually_log_le_rpow {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ s := by
  simpa only [one_mul] using eventually_log_le_mul_rpow hs one_pos

private theorem eventually_square_log_le :
    ∀ᶠ Y : ℕ in atTop, logSize Y ^ 2 ≤ (Y : ℝ) := by
  filter_upwards [tendsto_logSize.eventually (isLittleO_rpow_exp_atTop 2).eventuallyLE,
    eventually_gt_atTop (0 : ℕ)] with Y h hY
  change ‖logSize Y ^ (2 : ℝ)‖ ≤ ‖Real.exp (logSize Y)‖ at h
  rw [Real.rpow_ofNat, Real.exp_log (by exact_mod_cast hY : 0 < (Y : ℝ))] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (logSize Y)),
    abs_of_nonneg (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)] using h

private theorem eventually_phase_comparison (hmrt : MRTStatement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℕ in atTop, ∀ H : ℕ,
      logSize Y ^ (1 / 8 : ℝ) ≤ (H : ℝ) → (H : ℝ) ≤ logSize Y →
      omegaPhaseComparisonCost (1 / 4) Y H ≤ C * ell Y ^ (-(13 / 16) : ℝ) := by
  obtain ⟨C₀, hC₀, hlow⟩ := eventually_expect_omegaPhase_shortMean_sub_le
  obtain ⟨C₁, c, hC₁, hc, hhigh⟩ := omegaPhase_shortExponentialIntegral_highArc hmrt
  let B : ℝ := Real.sqrt (20 / c) + 1
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith [Real.sqrt_nonneg (20 / c)]
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBcoef : 1 ≤ (c / 20) * B ^ 2 := by
    have hs : 20 / c ≤ B ^ 2 := by
      dsimp only [B]
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 20 / c), Real.sqrt_nonneg (20 / c)]
    have hs' := (div_le_iff₀ hc).mp hs
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by norm_num)).mpr (by simpa [mul_comm] using hs')
  have h2Y : Tendsto (fun Y : ℕ => 2 * Y) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have hclean : ∀ᶠ Y : ℕ in atTop,
      logSize Y ^ (-(1 / 700) : ℝ) ≤ (ell Y)⁻¹ := by
    filter_upwards [tendsto_logSize.eventually (eventually_log_le_rpow
      (show 0 < (1 / 700 : ℝ) by norm_num)), tendsto_ell.eventually (eventually_ge_atTop 1),
      tendsto_logSize.eventually_ge_atTop 1] with Y hY he hL
    rw [Real.rpow_neg (by linarith : 0 ≤ logSize Y)]
    exact inv_anti₀ (by linarith) hY
  have hcut : ∀ᶠ Y : ℕ in atTop, ell Y ^ (-(7 / 16) : ℝ) ≤ 1 / 4 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 16)).comp tendsto_ell).eventually
      (gt_mem_nhds (by norm_num)) |>.mono fun _ h => h.le
  refine ⟨4 * C₀ + 4 + 20 * C₁ + 1, by positivity, ?_⟩
  filter_upwards [hlow, h2Y.eventually hhigh, eventually_ge_atTop (2 : ℕ),
    tendsto_logSize.eventually_ge_atTop 2, tendsto_ell.eventually_ge_atTop 1,
    tendsto_logSize.eventually ((tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1 / 8)).eventually_ge_atTop 10),
    tendsto_ell.eventually (eventually_log_le_rpow (by norm_num : (0 : ℝ) < 1 / 8)),
    tendsto_ell.eventually (eventually_log_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 8)
      (show 0 < 1 / B ^ 2 by positivity)), tendsto_ell.eventually_ge_atTop (Real.exp 1),
    eventually_square_log_le, hclean, hcut]
      with Y hl hh hY hL hℓ h10 hlog hcutLog heLarge hsq hclean hcut
  intro H hHlo hHhi
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hLpos : 0 < logSize Y := by linarith
  have hℓpos : 0 < ell Y := by linarith
  have hℓL : ell Y ≤ logSize Y := by linarith [Real.log_le_sub_one_of_pos hLpos]
  have hH10 : 10 ≤ H := by exact_mod_cast h10.trans hHlo
  have hHpos : 0 < H := by omega
  have hHY : H ≤ Y := by
    have hYlog : logSize Y ≤ (Y : ℝ) - 1 := Real.log_le_sub_one_of_pos hYpos
    exact_mod_cast hHhi.trans (hYlog.trans (by linarith : (Y : ℝ) - 1 ≤ Y))
  have hℓinv : (ell Y)⁻¹ = ell Y ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg hℓpos.le, Real.rpow_one]
  have hstrip : (H : ℝ) / Y ≤ (ell Y)⁻¹ := by
    rw [div_le_iff₀ hYpos, inv_mul_eq_div, le_div_iff₀ hℓpos]
    calc
      (H : ℝ) * ell Y ≤ logSize Y * logSize Y :=
        mul_le_mul hHhi hℓL hℓpos.le hLpos.le
      _ ≤ _ := by simpa only [pow_two] using hsq
  have hlogell : 1 ≤ Real.log (ell Y) := by
    rw [Real.le_log_iff_exp_le hℓpos]
    exact heLarge
  let e := B * Real.sqrt (Real.log (ell Y) / ell Y)
  have he : 0 < e := mul_pos hBpos (Real.sqrt_pos.2 (div_pos (by linarith) hℓpos))
  have heSq : e ^ 2 * ell Y = B ^ 2 * Real.log (ell Y) := by
    dsimp only [e]
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ hℓpos.ne']
  have hcutSq : (ell Y ^ (-(7 / 16) : ℝ)) ^ 2 * ell Y = ell Y ^ (1 / 8 : ℝ) := by
    have h : (ell Y ^ (-(7 / 16) : ℝ)) ^ 2 = ell Y ^ (-(7 / 8) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]
      norm_num
    rw [h]
    calc
      _ = ell Y ^ (-(7 / 8) : ℝ) * ell Y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hℓpos]; norm_num
  have hcutPow : e ≤ ell Y ^ (-(7 / 16) : ℝ) := by
    apply (sq_le_sq₀ he.le (Real.rpow_nonneg hℓpos.le _)).mp
    apply (le_of_mul_le_mul_right _ hℓpos)
    rw [heSq, hcutSq]
    have h := mul_le_mul_of_nonneg_left hcutLog (sq_nonneg B)
    convert h using 1
    field_simp
  have heδ : e ≤ 1 / 4 := hcutPow.trans hcut
  have hheight : 4 / ((2 * Y : ℕ) : ℝ) ≤ e := by
    have hinv : 0 ≤ (ell Y)⁻¹ := by positivity
    have hinv₁ : (ell Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
    have hinv_e : (ell Y)⁻¹ ≤ e := by
      apply (sq_le_sq₀ hinv he.le).mp
      apply (le_of_mul_le_mul_right _ hℓpos)
      rw [heSq, show (ell Y)⁻¹ ^ 2 * ell Y = (ell Y)⁻¹ by field_simp]
      have hBsq : (1 : ℝ) ≤ B ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hB 2
      exact hinv₁.trans (one_le_mul_of_one_le_of_one_le hBsq hlogell)
    refine le_trans ?_ hinv_e
    push_cast
    rw [show (4 : ℝ) / (2 * Y) = 2 / Y by ring, div_le_iff₀ hYpos,
      inv_mul_eq_div, le_div_iff₀ hℓpos]
    calc
      2 * ell Y ≤ 2 * logSize Y := by gcongr
      _ ≤ logSize Y ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hL hLpos.le]
      _ ≤ (Y : ℝ) := hsq
  have hL₂ : logSize Y ≤ logSize (2 * Y) :=
    Real.log_le_log hYpos (by exact_mod_cast (show Y ≤ 2 * Y by omega))
  have hℓ₂ : ell Y ≤ ell (2 * Y) := Real.log_le_log hLpos hL₂
  have hlogHlo : ell Y / 8 ≤ Real.log (H : ℝ) := by
    have ht := Real.log_le_log (Real.rpow_pos_of_pos hLpos _) hHlo
    rw [Real.log_rpow hLpos] at ht
    linarith
  have hlogHhi : Real.log (H : ℝ) ≤ ell Y :=
    Real.log_le_log (by positivity) hHhi
  have hlogHpos : 0 < Real.log (H : ℝ) := by linarith
  have hshortErr : mrtShortError (2 * Y) H ≤ 9 * ell Y ^ (-(13 / 16) : ℝ) := by
    unfold mrtShortError
    have h₁ : Real.log (Real.log (H : ℝ)) / Real.log (H : ℝ) ≤
        8 * ell Y ^ (-(7 / 8) : ℝ) := by
      have hup := (Real.log_le_log hlogHpos hlogHhi).trans hlog
      apply (div_le_iff₀ hlogHpos).mpr
      calc
        _ ≤ ell Y ^ (1 / 8 : ℝ) := hup
        _ = (8 * ell Y ^ (-(7 / 8) : ℝ)) * (ell Y / 8) := by
          calc
            _ = ell Y ^ (-(7 / 8) : ℝ) * ell Y ^ (1 : ℝ) := by
              rw [← Real.rpow_add hℓpos]
              norm_num
            _ = _ := by rw [Real.rpow_one]; ring
        _ ≤ _ := by gcongr
    have h₂ : logSize (2 * Y) ^ (-(1 / 700) : ℝ) ≤ (ell Y)⁻¹ :=
      (Real.rpow_le_rpow_of_nonpos hLpos hL₂ (by norm_num)).trans hclean
    rw [hℓinv] at h₂
    have hmono₁ := Real.rpow_le_rpow_of_exponent_le hℓ
      (show (-(7 / 8) : ℝ) ≤ -(13 / 16) by norm_num)
    have hmono₂ := Real.rpow_le_rpow_of_exponent_le hℓ
      (show (-(1 : ℝ)) ≤ -(13 / 16) by norm_num)
    linarith
  let F := fun θ : ℝ =>
    𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖
  have hF : Continuous F := by
    unfold F shortOmegaPhaseMean dyadicOmegaPhaseMean omegaPhase
    simp only [expect_eq_sum_div_card]
    fun_prop
  have hlow' (θ : ℝ) (hθ : |θ| ≤ e) : F θ ≤ (2 * C₀ + 2) * ell Y ^ (-(3 / 8) : ℝ) := by
    have h : (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ - lowArcModel Y θ‖) ≤
        C₀ * ell Y ^ (-(3 / 8) : ℝ) := hl H θ hHlo hHY (hθ.trans hcutPow)
    have ht := expect_shortOmegaPhaseMean_sub_empirical_le (by omega : 0 < Y)
      hHpos hHY θ (lowArcModel Y θ)
    have hmono := (hℓinv.le.trans (Real.rpow_le_rpow_of_exponent_le hℓ
      (show (-(1 : ℝ)) ≤ -(3 / 8) by norm_num)))
    rw [mul_div_assoc] at ht
    calc
      _ ≤ 2 * (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ - lowArcModel Y θ‖) +
          2 * ((H : ℝ) / Y) := ht
      _ ≤ 2 * (C₀ * ell Y ^ (-(3 / 8) : ℝ)) + 2 * ell Y ^ (-(3 / 8) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left h (by norm_num))
          (mul_le_mul_of_nonneg_left (hstrip.trans hmono) (by norm_num))
      _ = _ := by ring
  have hhigh' (θ : ℝ) (hle : e ≤ |θ|) (hθ : |θ| ≤ 1 / 4) :
      F θ ≤ (40 * C₁ + 2) * ell Y ^ (-(13 / 16) : ℝ) := by
    have hangle : B ^ 2 * Real.log (ell Y) ≤ θ ^ 2 * ell (2 * Y) := by
      rw [← heSq, ← sq_abs θ]
      gcongr
    have hExp : Real.exp (-(c * θ ^ 2 * ell (2 * Y)) / 20) ≤ (ell Y)⁻¹ := by
      have hs : Real.log (ell Y) ≤ (c / 20) * (θ ^ 2 * ell (2 * Y)) := calc
        _ = 1 * Real.log (ell Y) := by ring
        _ ≤ ((c / 20) * B ^ 2) * Real.log (ell Y) :=
          mul_le_mul_of_nonneg_right hBcoef (by linarith)
        _ = (c / 20) * (B ^ 2 * Real.log (ell Y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hangle (by positivity)
      calc
        _ ≤ Real.exp (-Real.log (ell Y)) := Real.exp_le_exp.mpr (by nlinarith only [hs])
        _ = _ := by rw [Real.exp_neg, Real.exp_log hℓpos]
    have hmrt := hh H θ hH10 (hHY.trans (by omega)) (hheight.trans hle) hθ
    have hmean := expect_norm_shortOmegaPhaseMean_le_mrt (by omega : 0 < Y) hHpos θ
    have hmean' : (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ‖) ≤
        2 * C₁ * (Real.exp (-(c * θ ^ 2 * ell (2 * Y)) / 20) + mrtShortError (2 * Y) H) := by
      apply hmean.trans
      apply (div_le_iff₀ (show 0 < (H : ℝ) * Y by positivity)).mpr
      let E := Real.exp (-(c * θ ^ 2 * ell (2 * Y)) / 20) + mrtShortError (2 * Y) H
      change _ ≤ 2 * C₁ * E * ((H : ℝ) * Y)
      calc
        _ ≤ C₁ * (H : ℝ) * ((2 * Y : ℕ) : ℝ) * E := hmrt
        _ = _ := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          ring
    have ht := expect_shortOmegaPhaseMean_sub_empirical_le (by omega : 0 < Y)
      hHpos hHY θ 0
    simp only [sub_zero] at ht
    have hmono := hℓinv.le.trans (Real.rpow_le_rpow_of_exponent_le hℓ
      (show (-(1 : ℝ)) ≤ -(13 / 16) by norm_num))
    have hrate : Real.exp (-(c * θ ^ 2 * ell (2 * Y)) / 20) +
        mrtShortError (2 * Y) H ≤ 10 * ell Y ^ (-(13 / 16) : ℝ) := by linarith
    rw [mul_div_assoc] at ht
    calc
      _ ≤ 2 * (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ‖) + 2 * ((H : ℝ) / Y) := ht
      _ ≤ 2 * (2 * C₁ * (10 * ell Y ^ (-(13 / 16) : ℝ))) + 2 * ell Y ^ (-(13 / 16) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hmean'.trans
          (mul_le_mul_of_nonneg_left hrate (by positivity))) (by norm_num))
          (mul_le_mul_of_nonneg_left (hstrip.trans hmono) (by norm_num))
      _ = _ := by ring
  rw [omegaPhaseComparisonCost_eq_integral]
  change (∫ θ in -(1 / 4 : ℝ)..1 / 4, F θ) ≤ _
  have hb {a b M : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, F θ ≤ M) :
      (∫ θ in a..b, F θ) ≤ (b - a) * M := by
    calc
      _ ≤ ∫ _ in a..b, M := intervalIntegral.integral_mono_on hab
        (hF.intervalIntegrable _ _) intervalIntegrable_const h
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hleft := hb (M := (40 * C₁ + 2) * ell Y ^ (-(13 / 16) : ℝ))
    (show -(1 / 4 : ℝ) ≤ -e by linarith) (fun θ h =>
      hhigh' θ (by rw [abs_of_nonpos (by linarith [h.2])]; linarith [h.2])
        (abs_le.mpr ⟨h.1, by linarith [h.2]⟩))
  have hright := hb (M := (40 * C₁ + 2) * ell Y ^ (-(13 / 16) : ℝ))
    (show e ≤ (1 / 4 : ℝ) from heδ) (fun θ h =>
      hhigh' θ (by rw [abs_of_nonneg (he.le.trans h.1)]; exact h.1)
        (abs_le.mpr ⟨by linarith [h.1], h.2⟩))
  have hmiddle := hb (M := (2 * C₀ + 2) * ell Y ^ (-(3 / 8) : ℝ))
    (show -e ≤ e by linarith) (fun θ h => hlow' θ (abs_le.mpr h))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := e) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -e) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _)]
  have hmul : e * ell Y ^ (-(3 / 8) : ℝ) ≤ ell Y ^ (-(13 / 16) : ℝ) := by
    calc
      _ ≤ ell Y ^ (-(7 / 16) : ℝ) * ell Y ^ (-(3 / 8) : ℝ) :=
        mul_le_mul_of_nonneg_right hcutPow (by positivity)
      _ = _ := by rw [← Real.rpow_add hℓpos]; norm_num
  let M := (40 * C₁ + 2) * ell Y ^ (-(13 / 16) : ℝ)
  have houter : (1 / 4 - e) * M ≤ (1 / 4) * M :=
    mul_le_mul_of_nonneg_right (sub_le_self _ he.le) (by dsimp [M]; positivity)
  have hleft' : (∫ θ in -(1 / 4 : ℝ)..-e, F θ) ≤ (1 / 4) * M := by
    apply hleft.trans
    change (-e - -(1 / 4)) * M ≤ (1 / 4) * M
    rw [show -e - -(1 / 4) = (1 / 4 : ℝ) - e by ring]
    exact houter
  have hmiddle' : (∫ θ in -e..e, F θ) ≤ (4 * C₀ + 4) * ell Y ^ (-(13 / 16) : ℝ) := by
    apply hmiddle.trans
    calc
      _ = (4 * C₀ + 4) * (e * ell Y ^ (-(3 / 8) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  calc
    _ ≤ (1 / 4) * M + (4 * C₀ + 4) * ell Y ^ (-(13 / 16) : ℝ) + (1 / 4) * M :=
      add_le_add (add_le_add hleft' hmiddle') (hright.trans houter)
    _ = _ := by dsimp only [M]; ring

/-- For a fixed powerful part, the integrated error beats the number of
prime-factor levels in the retained band. -/
theorem tendsto_tau_omegaPhaseComparisonCost (hmrt : MRTStatement) {a : ℕ} (ha : 0 < a) :
    Tendsto (fun X : ℕ => (Real.log (Real.log (X : ℝ))) ^ (3 / 4 : ℝ) *
      omegaPhaseComparisonCost (1 / 4) (X / a) (tauWidth X / a + 1)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcost⟩ := eventually_phase_comparison hmrt
  have hdiv : Tendsto (fun X : ℕ => X / a) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n * a)).mono fun X hX =>
      (Nat.le_div_iff_mul_le ha).2 hX
  have hdecay := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
    (tendsto_ell.comp hdiv)).const_mul (2 ^ (3 / 4 : ℝ) * C)
  simp only [mul_zero] at hdecay
  refine tendsto_const_nhds.squeeze' hdecay
    ((tendsto_ell.eventually_ge_atTop 0).mono (fun X hX =>
      mul_nonneg (Real.rpow_nonneg hX _) (omegaPhaseComparisonCost_nonneg (by norm_num) _ _))) ?_
  filter_upwards [hdiv.eventually hcost, hdiv.eventually_ge_atTop (2 * a),
    (tendsto_ell.comp hdiv).eventually_ge_atTop 1,
    (tendsto_logSize.comp hdiv).eventually_ge_atTop 2,
    (tendsto_logSize.comp hdiv).eventually ((tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1 / 8)).eventually_ge_atTop (a : ℝ)),
    tendsto_logSize.eventually ((tendsto_rpow_neg_atTop (by norm_num :
      (0 : ℝ) < 3 / 4)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))]
    with X hcost hYa hℓ hL haL hsmall
  let Y := X / a
  let H := tauWidth X / a + 1
  change 1 ≤ ell Y at hℓ
  change 2 ≤ logSize Y at hL
  change (a : ℝ) ≤ logSize Y ^ (1 / 8 : ℝ) at haL
  have hYpos : (0 : ℝ) < Y := by
    have : 0 < Y := by dsimp [Y]; omega
    exact_mod_cast this
  have hYX : Y ≤ X := Nat.div_le_self _ _
  have hXY : X ≤ Y ^ 2 := by
    have h := Nat.div_add_mod X a
    have hm := Nat.mod_lt X ha
    change 2 * a ≤ Y at hYa
    change a * Y + X % a = X at h
    have hYnat : 0 < Y := by omega
    calc
      X ≤ a * Y + a := by omega
      _ = a * (Y + 1) := by ring
      _ ≤ a * (2 * Y) := Nat.mul_le_mul_left _ (by omega)
      _ = (2 * a) * Y := by ring
      _ ≤ Y ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hYa
  have hlog₁ : logSize Y ≤ logSize X :=
    Real.log_le_log hYpos (by exact_mod_cast hYX)
  have hlog₂ : logSize X ≤ 2 * logSize Y := by
    have hXpos : (0 : ℝ) < X := hYpos.trans_le (by exact_mod_cast hYX)
    calc
      _ ≤ Real.log ((Y : ℝ) ^ 2) := Real.log_le_log hXpos (by exact_mod_cast hXY)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hLpos : 0 < logSize Y := by linarith
  have hLXpos : 0 < logSize X := hLpos.trans_le hlog₁
  have hℓpos : 0 < ell Y := by linarith
  have hℓX : 0 ≤ ell X := Real.log_nonneg (by linarith)
  have hlogs : ell X ≤ 2 * ell Y := by
    have h := Real.log_le_log hLXpos hlog₂
    rw [Real.log_mul (by norm_num) hLpos.ne'] at h
    change ell X ≤ Real.log 2 + ell Y at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hHlo : logSize Y ^ (1 / 8 : ℝ) ≤ (H : ℝ) := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    apply (le_of_mul_le_mul_left _ ha')
    have hnat : tauWidth X + 1 ≤ a * H := by
      have := Nat.div_add_mod (tauWidth X) a
      have := Nat.mod_lt (tauWidth X) ha
      dsimp only [H]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hfloor := Nat.lt_floor_add_one (logSize X ^ (1 / 4 : ℝ))
    change logSize X ^ (1 / 4 : ℝ) < (tauWidth X : ℝ) + 1 at hfloor
    calc
      _ ≤ logSize Y ^ (1 / 8 : ℝ) * logSize Y ^ (1 / 8 : ℝ) := by gcongr
      _ = logSize Y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
      _ ≤ logSize X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hLpos.le hlog₁ (by norm_num)
      _ ≤ (tauWidth X : ℝ) + 1 := hfloor.le
      _ ≤ _ := by exact_mod_cast hnat
  have hHhi : (H : ℝ) ≤ logSize Y := by
    have hnat : H ≤ tauWidth X + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) _
    have hfloor : (tauWidth X : ℝ) ≤ logSize X ^ (1 / 4 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hLXpos.le _)
    have hp : logSize X ^ (1 / 4 : ℝ) ≤ logSize X / 4 := by
      calc
        _ = logSize X ^ (-(3 / 4) : ℝ) * logSize X ^ (1 : ℝ) := by
          rw [← Real.rpow_add hLXpos]
          norm_num
        _ = logSize X ^ (-(3 / 4) : ℝ) * logSize X := by rw [Real.rpow_one]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hsmall.le hLXpos.le]
    have hnat' : (H : ℝ) ≤ (tauWidth X : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hbound := hcost H hHlo hHhi
  change ell X ^ (3 / 4 : ℝ) * omegaPhaseComparisonCost (1 / 4) Y H ≤
    2 ^ (3 / 4 : ℝ) * C * ell Y ^ (-(1 / 16) : ℝ)
  calc
    _ ≤ (2 * ell Y) ^ (3 / 4 : ℝ) * (C * ell Y ^ (-(13 / 16) : ℝ)) :=
      mul_le_mul (Real.rpow_le_rpow hℓX hlogs (by norm_num)) hbound
        (omegaPhaseComparisonCost_nonneg (by norm_num) _ _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hℓpos.le,
        mul_mul_mul_comm, ← Real.rpow_add hℓpos]
      norm_num

end Erdos122.Tau
