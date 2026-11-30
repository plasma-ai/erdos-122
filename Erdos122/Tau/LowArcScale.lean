module

public import Erdos122.Tau.LowArc
public import Erdos122.Tau.Mertens
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale estimates for the low arc

The finite prime-indicator estimate is uniform in the interval length and
frequency on the scales used for the divisor-count comparison.
-/

@[expose] public section

namespace Erdos122.Tau

open Filter Finset
open scoped BigOperators Topology

/-- Degree retained in the finite prime-residue comparison. -/
noncomputable def lowArcDegree (Y : ℕ) : ℕ :=
  ⌈Real.log (Real.log (Y : ℝ))⌉₊

/-- Real cutoff for the prime factors retained in the low-arc model. -/
noncomputable def lowArcPrimeLimit (Y : ℕ) : ℝ :=
  (Y : ℝ) ^ (1 / (100 * (lowArcDegree Y : ℝ)))

/-- The independent uniform-residue mean for the primes retained on the low arc. -/
noncomputable def lowArcModel (Y : ℕ) (θ : ℝ) : ℂ :=
  truncatedPrimeMean (primesUpTo ⌊lowArcPrimeLimit Y⌋₊)
    (Complex.exp ((θ : ℂ) * Complex.I))

private theorem tendsto_lowArc_log_log :
    Tendsto (fun Y : ℕ => Real.log (Real.log (Y : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem eventually_mul_rpow_le_exp {a : ℝ} (ha : 0 < a) (k C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ k ≤ Real.exp (a * x) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_exp_mul_div_rpow_atTop k a ha).eventually_ge_atTop C] with x hx h
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mp h

private theorem eventually_mul_exp_neg_le_rpow {a : ℝ} (ha : 0 < a) (k C s : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ k * Real.exp (-a * x) ≤ x ^ s := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_le_exp ha (k - s) C] with x hx h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc
    _ = (C * x ^ (k - s)) * x ^ s := by
      rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
    _ ≤ Real.exp (a * x) * x ^ s := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := mul_comm _ _

private theorem primesUpTo_mono : Monotone primesUpTo := by
  intro a b hab p hp
  rcases mem_filter.mp hp with ⟨hp, hprime⟩
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hp).trans_le (Nat.succ_le_succ hab)), hprime⟩

private theorem card_primesUpTo_le (Z : ℕ) : (primesUpTo Z).card ≤ Z := by
  calc
    _ ≤ (Icc 1 Z).card := card_le_card fun p hp =>
      mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_lt.le,
        Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩
    _ = _ := by simp

private theorem prod_prime_reciprocal_le_exp (Z : ℕ) :
    (∏ p ∈ primesUpTo Z, (1 + (p : ℝ)⁻¹)) ≤ Real.exp (primeReciprocalSum Z) := by
  change _ ≤ Real.exp (∑ p ∈ primesUpTo Z, (p : ℝ)⁻¹)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => by positivity) (fun p _ => by
    simpa only [add_comm] using Real.add_one_le_exp ((p : ℝ)⁻¹))

private theorem primeResidueError_scale_le {Y r : ℕ} {x W C K : ℝ}
    (hx : 1 ≤ x) (hY : 1 ≤ (Y : ℝ)) (hlog : x ≤ Real.log (Y : ℝ))
    (hr : x ≤ (r : ℝ)) (hr' : (r : ℝ) ≤ 2 * x)
    (hW : W = (Y : ℝ) ^ (1 / (100 * (r : ℝ)))) (hW₂ : 2 ≤ W)
    (hS : primeReciprocalSum ⌊W⌋₊ ≤ x + C) (hK₀ : 0 ≤ K) (hK : K ≤ Real.exp (-3)) :
    primeResidueError (primesUpTo ⌊W⌋₊) r Y K ≤
      3 * x * Real.exp (-(1 / 2 : ℝ) * x) + (2 * Real.exp C) * Real.exp (-(2 : ℝ) * x) := by
  have hrpos : 0 < (r : ℝ) := by linarith
  have hYpos : 0 < (Y : ℝ) := by linarith
  have hcard : ((max 1 (primesUpTo ⌊W⌋₊).card : ℕ) : ℝ) ≤ W := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) ((by exact_mod_cast card_primesUpTo_le ⌊W⌋₊ :
      ((primesUpTo ⌊W⌋₊).card : ℝ) ≤ (⌊W⌋₊ : ℝ)).trans (Nat.floor_le (by linarith)))
  have hpow : W ^ r / (Y : ℝ) = (Y : ℝ) ^ (-(99 / 100) : ℝ) := by
    rw [hW, ← Real.rpow_natCast _ r, ← Real.rpow_mul hYpos.le, ← Real.rpow_sub_one hYpos.ne']
    congr 1
    field_simp
    ring
  have hdecay : W ^ r / (Y : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [hpow, Real.rpow_def_of_pos hYpos, Real.exp_le_exp]
    nlinarith
  have hE₁ : (r + 1 : ℝ) * (max 1 (primesUpTo ⌊W⌋₊).card : ℕ) ^ r / Y ≤
      3 * x * Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [mul_div_assoc]
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard r) hYpos.le).trans hdecay
  have hE₂ : 2 * K ^ r * (∏ p ∈ primesUpTo ⌊W⌋₊, (1 + (p : ℝ)⁻¹)) ≤
      (2 * Real.exp C) * Real.exp (-(2 : ℝ) * x) := by
    calc
      _ ≤ 2 * (Real.exp (-3)) ^ r * Real.exp (x + C) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK₀ hK r) (by norm_num))
          ((prod_prime_reciprocal_le_exp _).trans (Real.exp_le_exp.mpr hS))
          (prod_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * Real.exp ((r : ℝ) * (-3) + (x + C)) := by
        rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ 2 * Real.exp (C + (-(2 : ℝ) * x)) := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = _ := by rw [Real.exp_add, mul_assoc]
  exact add_le_add hE₁ hE₂

private theorem lowArc_tail_sum_le {Y Z : ℕ} (hY : 0 < Y) (hZ : Z ≤ 3 * Y) :
    ∑ p ∈ primesUpTo (3 * Y) \ primesUpTo Z, (1 / (p : ℝ) + 1 / (Y : ℝ)) ≤
      primeReciprocalSum (3 * Y) - primeReciprocalSum Z + 3 := by
  have hY' : 0 < (Y : ℝ) := by exact_mod_cast hY
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have hsum : (∑ p ∈ primesUpTo (3 * Y) \ primesUpTo Z, 1 / (p : ℝ)) =
      primeReciprocalSum (3 * Y) - primeReciprocalSum Z := by
    apply eq_sub_of_add_eq
    simpa only [one_div, primeReciprocalSum, primesUpTo] using
      (sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) (primesUpTo_mono hZ))
  rw [hsum]
  refine add_le_add (le_refl _) ?_
  rw [← div_eq_mul_one_div, div_le_iff₀ hY']
  exact_mod_cast (card_le_card sdiff_subset).trans (card_primesUpTo_le (3 * Y))

private theorem lowArc_covariance_sum_le {Z H : ℕ}
    (hH : 0 < (H : ℝ)) (hS : primeReciprocalSum Z ≤ (H : ℝ)) :
    ∑ p ∈ primesUpTo Z, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H)) ≤
      2 * (∑' p : ℕ, 1 / (p : ℝ) ^ 2) + 1 := by
  have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hrecip : (∑ p ∈ primesUpTo Z, 1 / ((p : ℝ) * H)) =
      primeReciprocalSum Z / (H : ℝ) := by
    simp only [primeReciprocalSum, primesUpTo, div_eq_mul_inv, mul_inv, one_mul, sum_mul]
  rw [sum_add_distrib, hrecip]
  refine add_le_add ?_ ((div_le_iff₀ hH).mpr (by simpa using hS))
  calc
    _ = 2 * ∑ p ∈ primesUpTo Z, 1 / (p : ℝ) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => div_eq_mul_one_div _ _
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ => by positivity) (by norm_num)

/-- The mean absolute model deviation on the low arc. The width range includes
every fixed positive multiple of the fourth root of the logarithm, after rounding. -/
theorem eventually_expect_omegaPhase_shortMean_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℕ in atTop, ∀ (H : ℕ) (θ : ℝ),
      (Real.log (Y : ℝ)) ^ (1 / 8 : ℝ) ≤ (H : ℝ) → H ≤ Y →
      |θ| ≤ (Real.log (Real.log (Y : ℝ))) ^ (-(7 / 16) : ℝ) →
      (𝔼 n ∈ Ico Y (2 * Y), ‖(𝔼 j ∈ Ico 1 (H + 1), omegaPhase θ (n + j)) - lowArcModel Y θ‖) ≤
        C * (Real.log (Real.log (Y : ℝ))) ^ (-(3 / 8) : ℝ) := by
  obtain ⟨C, hC₀, hC⟩ := exists_primeReciprocalSum_floor_sub_log_log_le
  let A := 2 * C + Real.log 2 + Real.log 200 + 3
  let D := 2 * (∑' p : ℕ, 1 / (p : ℝ) ^ 2) + 1
  have hA : 0 ≤ A := by
    dsimp [A]
    linarith [Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num),
      Real.log_nonneg (show 1 ≤ (200 : ℝ) by norm_num)]
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)) zero_le_one
  refine ⟨Real.sqrt (6 + D) + (A + 1), by positivity, ?_⟩
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (-(7 / 16) : ℝ) < Real.exp (-3) / 2 :=
    (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 16))).2 _
      (by positivity)
  have hlog : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 16 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).bound one_pos] with x hx h
    exact (Real.le_norm_self _).trans (by
      simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx _)] using h)
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    tendsto_lowArc_log_log.eventually_ge_atTop (max 1 C),
    tendsto_lowArc_log_log.eventually (eventually_mul_rpow_le_exp one_pos 1 400),
    tendsto_lowArc_log_log.eventually (eventually_mul_rpow_le_exp (by norm_num : (0 : ℝ) < 1 / 8) 1 2),
    tendsto_lowArc_log_log.eventually (eventually_mul_exp_neg_le_rpow
      (by norm_num : (0 : ℝ) < 1 / 2) 1 3 (-4)),
    tendsto_lowArc_log_log.eventually (eventually_mul_exp_neg_le_rpow
      (by norm_num : (0 : ℝ) < 2) 0 (2 * Real.exp C) (-4)),
    tendsto_lowArc_log_log.eventually hsmall, tendsto_lowArc_log_log.eventually hlog]
    with Y hY hx hlarge hwidth hE₁ hE₂ hsmall hlog
  intro H θ hH hHY hθ
  let x := Real.log (Real.log (Y : ℝ))
  let r := lowArcDegree Y
  let W := lowArcPrimeLimit Y
  let Z := ⌊W⌋₊
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hx₁ : 1 ≤ x := (le_max_left _ _).trans hx
  have hx₀ : 0 < x := by linarith
  have hY₃ : (3 : ℝ) ≤ Y := by exact_mod_cast hY
  have hY₀ : 0 < (Y : ℝ) := by linarith
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by linarith)
  have hex : Real.exp x = Real.log (Y : ℝ) := Real.exp_log hlogY
  have hxlog : x ≤ Real.log (Y : ℝ) := by linarith [Real.add_one_le_exp x]
  have hr : x ≤ (r : ℝ) := Nat.le_ceil x
  have hr' : (r : ℝ) ≤ 2 * x := by
    have hceil : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one hx₀.le
    linarith
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hlogW : Real.log W = Real.log (Y : ℝ) / (100 * (r : ℝ)) := by
    change Real.log ((Y : ℝ) ^ (1 / (100 * (r : ℝ)))) = _
    rw [Real.log_rpow hY₀]
    ring
  have hW₂ : 2 ≤ W := by
    have hlog₂ : Real.log 2 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hW₀ : 0 < W := Real.rpow_pos_of_pos hY₀ _
    apply (Real.log_le_log_iff (by norm_num) hW₀).mp
    refine hlog₂.trans ?_
    rw [hlogW, le_div_iff₀ (by positivity), ← hex]
    have hlarge' : 400 * x ≤ Real.exp x := by simpa only [Real.rpow_one, one_mul] using hlarge
    linarith
  have hWY : W ≤ (Y : ℝ) := by
    have he : 1 / (100 * (r : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      W ≤ (Y : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) he
      _ = _ := Real.rpow_one _
  have hZY : Z ≤ Y := Nat.floor_le_of_le hWY
  have hZ₃Y : Z ≤ 3 * Y := by omega
  have hWlog : 0 < Real.log W := Real.log_pos (by linarith)
  have hWloglog : Real.log (Real.log W) = x - Real.log (100 * (r : ℝ)) := by
    rw [hlogW, Real.log_div hlogY.ne' (by positivity)]
  have hWsum := abs_le.mp (hC W hW₂)
  change -C ≤ primeReciprocalSum Z - Real.log (Real.log W) ∧
    primeReciprocalSum Z - Real.log (Real.log W) ≤ C at hWsum
  have hS : primeReciprocalSum Z ≤ x + C := by
    have h := Real.log_le_log hWlog (Real.log_le_log (by linarith : 0 < W) hWY)
    linarith only [h, hWsum.2]
  have hHreal : 0 < (H : ℝ) := (Real.rpow_pos_of_pos hlogY _).trans_le hH
  have hHS : primeReciprocalSum Z ≤ (H : ℝ) := by
    have hw : 2 * x ≤ Real.exp ((1 / 8 : ℝ) * x) := by
      simpa only [Real.rpow_one] using hwidth
    have hw' : Real.exp ((1 / 8 : ℝ) * x) = (Real.log (Y : ℝ)) ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hlogY, mul_comm]
    rw [hw'] at hw
    have hCx : C ≤ x := (le_max_right _ _).trans hx
    exact hS.trans ((show x + C ≤ 2 * x by linarith).trans (hw.trans hH))
  have hcov := lowArc_covariance_sum_le hHreal hHS
  have h3Y : (2 : ℝ) ≤ (3 * Y : ℕ) := by push_cast; linarith
  have h3Ylog : Real.log ((3 * Y : ℕ) : ℝ) = Real.log 3 + Real.log (Y : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hY₀.ne']
  have h3Yloglog : Real.log (Real.log ((3 * Y : ℕ) : ℝ)) ≤ x + Real.log 2 := by
    have h := Real.log_le_log (by linarith : 0 < (3 : ℝ)) hY₃
    rw [h3Ylog, add_comm x, show Real.log 2 + x = Real.log (2 * Real.log (Y : ℝ)) by
      rw [Real.log_mul (by norm_num) hlogY.ne']]
    exact Real.log_le_log (by linarith [Real.log_pos (show (1 : ℝ) < 3 by norm_num)]) (by linarith)
  have h3Ysum := (abs_le.mp (hC ((3 * Y : ℕ) : ℝ) h3Y)).2
  rw [Nat.floor_natCast] at h3Ysum
  have hlogr : Real.log (100 * (r : ℝ)) ≤ Real.log 200 + Real.log x := by
    rw [← Real.log_mul (by norm_num) hx₀.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have htail : (∑ p ∈ primesUpTo (3 * Y) \ primesUpTo Z, (1 / (p : ℝ) + 1 / (Y : ℝ))) ≤
      A + Real.log x := by
    refine (lowArc_tail_sum_le (by omega) hZ₃Y).trans ?_
    dsimp [A]
    linarith only [hWsum.1, hWloglog, h3Ysum, h3Yloglog, hlogr]
  have hθ₁ : |θ| ≤ 1 / 2 := by
    exact hθ.trans (hsmall.le.trans (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by norm_num)) (by norm_num)))
  have hz := norm_exp_phase_sub_one_le θ
  change ‖z - 1‖ ≤ |θ| at hz
  have hK : 2 * ‖z - 1‖ ≤ Real.exp (-3) := by
    linarith only [hz, hθ, hsmall]
  have hE : primeResidueError (primesUpTo Z) r Y (2 * ‖z - 1‖) ≤ 2 * x ^ (-(4 : ℝ)) := by
    refine (primeResidueError_scale_le hx₁ (by linarith) hxlog hr hr' rfl hW₂ hS
      (by positivity) hK).trans ?_
    simp only [Real.rpow_one] at hE₁
    simp only [Real.rpow_zero, mul_one] at hE₂
    linarith only [hE₁, hE₂]
  have hb := expect_omegaPhase_shortMean_sub_le (a := Y) (b := 2 * Y) (B := 3 * Y)
    (Z := Z) (H := H) (by omega) (by omega) (by exact_mod_cast hHreal) (by omega) hZ₃Y r hθ₁
  have hdiff : 2 * Y - Y = Y := by omega
  simp only [hdiff] at hb
  refine hb.trans ?_
  have hpow : x ^ (-(3 / 8) : ℝ) * x ^ (-(3 / 8) : ℝ) = x ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add hx₀]
    norm_num
  have hnormsq : ‖z - 1‖ ^ 2 ≤ x ^ (-(3 / 4) : ℝ) := by
    calc
      _ ≤ (x ^ (-(7 / 16) : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz.trans hθ) _
      _ = x ^ (-(7 / 8) : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx₀.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
  have hroot : Real.sqrt (3 * primeResidueError (primesUpTo Z) r Y (2 * ‖z - 1‖) +
      ‖z - 1‖ ^ 2 * ∑ p ∈ primesUpTo Z, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H))) ≤
      Real.sqrt (6 + D) * x ^ (-(3 / 8) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      _ ≤ 3 * (2 * x ^ (-(4 : ℝ))) + x ^ (-(3 / 4) : ℝ) * D :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num))
          (mul_le_mul hnormsq hcov (by positivity) (by positivity))
      _ ≤ 3 * (2 * x ^ (-(3 / 4) : ℝ)) + x ^ (-(3 / 4) : ℝ) * D := by
        have hdecay : x ^ (-(4 : ℝ)) ≤ x ^ (-(3 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdecay (by norm_num)) (by norm_num)) (le_refl _)
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity), pow_two (x ^ (-(3 / 8) : ℝ)), hpow]
        ring
  have htail' : |θ| * (∑ p ∈ primesUpTo (3 * Y) \ primesUpTo Z, (1 / (p : ℝ) + 1 / (Y : ℝ))) ≤
      (A + 1) * x ^ (-(3 / 8) : ℝ) := by
    have hL : A + Real.log x ≤ (A + 1) * x ^ (1 / 16 : ℝ) := by
      have hpow₁ : 1 ≤ x ^ (1 / 16 : ℝ) := Real.one_le_rpow hx₁ (by norm_num)
      linarith only [hlog, hpow₁, mul_nonneg hA (sub_nonneg.mpr hpow₁)]
    calc
      _ ≤ (x ^ (-(7 / 16) : ℝ)) * ((A + 1) * x ^ (1 / 16 : ℝ)) :=
        mul_le_mul hθ (htail.trans hL) (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_left_comm, ← Real.rpow_add hx₀]
        norm_num
  change Real.sqrt _ + |θ| * _ ≤ (Real.sqrt (6 + D) + (A + 1)) * x ^ (-(3 / 8) : ℝ)
  rw [add_mul]
  exact add_le_add hroot htail'

end Erdos122.Tau
