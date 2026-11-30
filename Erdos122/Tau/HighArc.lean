module

public import Erdos122.Tau.LowArc

import Erdos122.Tau.Mertens
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import OAI.NumberTheory.TwoPoint.Halasz.HalaszWeakHurwitzTheorem
import OAI.NumberTheory.TwoPoint.ShortIntervals.MRTWeakVKApplications

/-!
# The high arc for the prime-factor phase

A power of the prime phase is close to the Liouville prime value. The distance
lower bound for Liouville at the squared cutoff and the elementary Mertens
estimate then give a distance lower bound for the original phase.
-/

public section

namespace Erdos122.Tau

open Filter Finset
open scoped BigOperators ComplexConjugate
open OAI.TwoPointCorrelations (liouville mrt_characterTwist_pow
  mrt_liouville_distance_sum mrt_weak_hurwitz_growth)

private theorem omegaPhase_multiplicative (θ : ℝ) : Multiplicative (omegaPhase θ) := by
  intro m n _ _ hcop
  unfold omegaPhase
  rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem omegaPhase_norm (θ : ℝ) (n : ℕ) : ‖omegaPhase θ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem omegaPhase_prime (θ : ℝ) {p : ℕ} (hp : p.Prime) :
    omegaPhase θ p = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp [omegaPhase, hp.primeFactors]

private theorem norm_add_one_sq_of_unit {v : ℂ} (hv : ‖v‖ = 1) :
    ‖v + 1‖ ^ 2 = 2 * (1 + v.re) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq v, hv]
  simp
  ring

private theorem norm_sub_sq_of_unit {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * (1 - (u * conj v).re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq u,
    Complex.normSq_eq_norm_sq v, hu, hv]
  ring

private theorem norm_pow_sub_pow_le_of_unit {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (r : ℕ) : ‖u ^ r - v ^ r‖ ≤ (r : ℝ) * ‖u - v‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, show u ^ r * u - v ^ r * v =
      (u ^ r - v ^ r) * u + v ^ r * (u - v) by ring]
    calc
      _ ≤ ‖(u ^ r - v ^ r) * u‖ + ‖v ^ r * (u - v)‖ := norm_add_le _ _
      _ ≤ (r : ℝ) * ‖u - v‖ + ‖u - v‖ := by
        rw [norm_mul, norm_mul, hu, norm_pow, hv, one_pow, mul_one, one_mul]
        exact add_le_add ih le_rfl
      _ = _ := by push_cast; ring

/-- Rounding down `π / |θ|` gives a power of the phase within `|θ|` of the
Liouville prime value. -/
private theorem exists_power_near_neg_one {θ : ℝ} (hθ : 0 < |θ|) (hsmall : |θ| ≤ 1 / 4) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) * |θ| ≤ 4 ∧
      ‖(Complex.exp ((θ : ℂ) * Complex.I)) ^ r + 1‖ ≤ |θ| := by
  let r := ⌊Real.pi / |θ|⌋₊
  have hrpos : 0 < r := by
    have h : (1 : ℕ) ≤ r := Nat.le_floor (by
      simp only [Nat.cast_one]
      exact (le_div_iff₀ hθ).2 (by linarith [Real.pi_gt_three]))
    omega
  have hrle : (r : ℝ) * |θ| ≤ Real.pi :=
    (le_div_iff₀ hθ).1 (Nat.floor_le (div_nonneg Real.pi_pos.le hθ.le))
  have hrlt : Real.pi < (r : ℝ) * |θ| + |θ| := by
    have h := (div_lt_iff₀ hθ).1 (Nat.lt_floor_add_one (Real.pi / |θ|))
    linarith
  refine ⟨r, hrpos, hrle.trans Real.pi_lt_four.le, ?_⟩
  have hpow : (Complex.exp ((θ : ℂ) * Complex.I)) ^ r =
      Complex.exp ((((r : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have hcos : Real.cos ((r : ℝ) * θ) = Real.cos ((r : ℝ) * |θ|) := by
    rcases le_or_gt 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  have heven : ‖Complex.exp ((((r : ℝ) * θ : ℝ) : ℂ) * Complex.I) + 1‖ =
      ‖Complex.exp ((((r : ℝ) * |θ| : ℝ) : ℂ) * Complex.I) + 1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [norm_add_one_sq_of_unit (Complex.norm_exp_ofReal_mul_I _),
      norm_add_one_sq_of_unit (Complex.norm_exp_ofReal_mul_I _),
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hcos]
  have hshift : Complex.exp ((((r : ℝ) * |θ| : ℝ) : ℂ) * Complex.I) + 1 =
      -(Complex.exp (((((r : ℝ) * |θ| - Real.pi) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [show ((((r : ℝ) * |θ| : ℝ) : ℂ) * Complex.I) =
      (((((r : ℝ) * |θ| - Real.pi) : ℝ) : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [hpow, heven, hshift, norm_neg]
  exact (norm_exp_phase_sub_one_le _).trans
    (by rw [abs_of_nonpos (sub_nonpos.mpr hrle)]; linarith)

/-- Compare the Liouville deficit of the powered twist with the deficit of the
original phase, including the zero character values on nonunits. -/
private theorem powered_deficit_le {u v : ℂ} {r : ℕ} (hr : 0 < r) (hu : ‖u‖ = 1)
    (hv : v = 0 ∨ ‖v‖ = 1) {a : ℝ} (ha : ‖u ^ r + 1‖ ≤ a) :
    1 + (v ^ r).re ≤ a ^ 2 + 2 * (r : ℝ) ^ 2 * (1 - (u * conj v).re) := by
  rcases hv with rfl | hv
  · simp only [zero_pow hr.ne', Complex.zero_re, add_zero, map_zero, mul_zero, sub_zero, mul_one]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hrsq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hr' 2
    linarith only [sq_nonneg a, hrsq]
  · have htri : ‖v ^ r + 1‖ ≤ a + (r : ℝ) * ‖u - v‖ := by
      rw [show v ^ r + 1 = (u ^ r + 1) + (v ^ r - u ^ r) by ring]
      exact (norm_add_le _ _).trans (add_le_add ha
        (by rw [norm_sub_rev]; exact norm_pow_sub_pow_le_of_unit hu hv r))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hvpow : ‖v ^ r‖ = 1 := by rw [norm_pow, hv, one_pow]
    rw [norm_add_one_sq_of_unit hvpow] at hsq
    have hprod : ((r : ℝ) * ‖u - v‖) ^ 2 =
        2 * (r : ℝ) ^ 2 * (1 - (u * conj v).re) := by
      rw [mul_pow, norm_sub_sq_of_unit hu hv]
      ring
    nlinarith only [hsq, hprod, sq_nonneg (a - (r : ℝ) * ‖u - v‖)]

private theorem characterTwist_zero_or_norm_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) (p : ℕ) : characterTwist χ t p = 0 ∨ ‖characterTwist χ t p‖ = 1 := by
  by_cases hp : IsUnit (p : ZMod q)
  · right
    simpa only [characterTwist, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      hp.unit_spec] using χ.unit_norm_eq_one hp.unit
  · left
    simp [characterTwist, χ.map_nonunit hp]

private theorem liouville_distance_le_of_le {M N : ℕ} (hMN : M ≤ N)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) :
    OAI.TwoPointCorrelations.squaredDistance liouville g N ≤
      OAI.TwoPointCorrelations.squaredDistance liouville g M +
        2 * (primeReciprocalSum N - primeReciprocalSum M) := by
  have hsub : OAI.TwoPointCorrelations.primesUpTo M ⊆
      OAI.TwoPointCorrelations.primesUpTo N :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hMN))
  rw [mrt_liouville_distance_sum, mrt_liouville_distance_sum]
  have hrecip :
      (∑ p ∈ OAI.TwoPointCorrelations.primesUpTo N \
        OAI.TwoPointCorrelations.primesUpTo M, (p : ℝ)⁻¹) =
        primeReciprocalSum N - primeReciprocalSum M :=
    eq_sub_of_add_eq (sum_sdiff hsub)
  have htail :
      (∑ p ∈ OAI.TwoPointCorrelations.primesUpTo N \
        OAI.TwoPointCorrelations.primesUpTo M, (1 + (g p).re) / (p : ℝ)) ≤
        2 * (primeReciprocalSum N - primeReciprocalSum M) := by
    rw [← hrecip, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (by linarith [(Complex.re_le_norm _).trans (hg p)]) (by positivity)
  rw [← sum_sdiff hsub]
  linarith only [htail]

private theorem powered_liouville_distance_le {q N r : ℕ} (χ : DirichletCharacter ℂ q)
    (t θ : ℝ) (hr : 0 < r)
    (hphase : ‖(Complex.exp ((θ : ℂ) * Complex.I)) ^ r + 1‖ ≤ |θ|) :
    OAI.TwoPointCorrelations.squaredDistance liouville
      (characterTwist (χ ^ r) ((r : ℝ) * t)) N ≤
    θ ^ 2 * primeReciprocalSum N +
      2 * (r : ℝ) ^ 2 * squaredDistance (omegaPhase θ) (characterTwist χ t) N := by
  rw [mrt_liouville_distance_sum]
  change (∑ p ∈ primesUpTo N, (1 + (characterTwist (χ ^ r) ((r : ℝ) * t) p).re) /
        (p : ℝ)) ≤
    θ ^ 2 * (∑ p ∈ primesUpTo N, (p : ℝ)⁻¹) +
      2 * (r : ℝ) ^ 2 * (∑ p ∈ primesUpTo N,
        (1 - (omegaPhase θ p * conj (characterTwist χ t p)).re) / (p : ℝ))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' : p.Prime := (mem_filter.mp hp).2
  have hpow : characterTwist (χ ^ r) ((r : ℝ) * t) p = (characterTwist χ t p) ^ r :=
    mrt_characterTwist_pow χ hr.ne' t p
  rw [hpow, omegaPhase_prime θ hp']
  simp only [div_eq_mul_inv, ← mul_assoc, ← add_mul]
  have hdeficit := powered_deficit_le hr (Complex.norm_exp_ofReal_mul_I θ)
    (characterTwist_zero_or_norm_one χ t p) hphase
  rw [sq_abs] at hdeficit
  exact mul_le_mul_of_nonneg_right hdeficit (by positivity)

/-- A uniform distance lower bound for the prime-factor phase, down to `4 / N`
in absolute frequency. -/
theorem mrtDistanceLowerBound_omegaPhase :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (H : ℕ) (θ : ℝ),
      4 / (N : ℝ) ≤ |θ| → |θ| ≤ 1 / 4 →
      MRTDistanceLowerBound (omegaPhase θ) N H (c * θ ^ 2 * Real.log (Real.log (N : ℝ))) := by
  obtain ⟨K, _, hliouville⟩ := mrt_weak_hurwitz_growth.liouville_distance
  obtain ⟨C, hC, hmertens⟩ := exists_primeReciprocalSum_sub_log_log_le
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hsquare : Tendsto (fun N : ℕ => N ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hlogtwo : 0 ≤ Real.log 2 := by positivity
  let R := K + 2 * Real.log 2 + 5 * C
  refine ⟨1 / 2560, by norm_num, ?_⟩
  filter_upwards [hsquare.eventually hliouville, hloglog.eventually (eventually_ge_atTop (40 * R)),
    eventually_ge_atTop (2 : ℕ)] with N hliouville hlarge hN
  intro H θ hθ hsmall q hq hqN χ t ht
  let ℓ := Real.log (Real.log (N : ℝ))
  change 40 * R ≤ ℓ at hlarge
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hθpos : 0 < |θ| := (div_pos (by norm_num) hNpos).trans_le hθ
  obtain ⟨r, hr, hrθ, hphase⟩ := exists_power_near_neg_one hθpos hsmall
  have hrN : (r : ℝ) ≤ N := by
    have hmul := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg r)
    rw [← mul_div_assoc, div_le_iff₀ hNpos] at hmul
    nlinarith [mul_le_mul_of_nonneg_right hrθ hNpos.le]
  have htN : |(r : ℝ) * t| ≤ ((N ^ 2 : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r), Nat.cast_pow, pow_two]
    exact mul_le_mul hrN ht (abs_nonneg t) hNpos.le
  have hNN : N ≤ N ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  have hlogN : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogmono : Real.log (N : ℝ) ≤ Real.log ((N ^ 2 : ℕ) : ℝ) :=
    Real.log_le_log hNpos (by exact_mod_cast hNN)
  have hqN2 : (q : ℝ) ≤ (Real.log ((N ^ 2 : ℕ) : ℝ)) ^ (1 / (125 : ℝ)) :=
    (hqN.trans (min_le_left _ _)).trans
      (Real.rpow_le_rpow hlogN.le hlogmono (by norm_num))
  have hℓsquare : Real.log (Real.log ((N ^ 2 : ℕ) : ℝ)) = ℓ + Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_two, Real.log_mul (by norm_num) hlogN.ne']
    change Real.log 2 + ℓ = ℓ + Real.log 2
    ring
  have hrecip := abs_le.mp (hmertens N hN)
  have hrecip2 := abs_le.mp (hmertens (N ^ 2) (hN.trans hNN))
  rw [hℓsquare] at hrecip2
  have htail : primeReciprocalSum (N ^ 2) - primeReciprocalSum N ≤ Real.log 2 + 2 * C := by
    change -C ≤ primeReciprocalSum N - ℓ ∧ _ at hrecip
    linarith [hrecip.1, hrecip2.2]
  have hrecipupper : primeReciprocalSum N ≤ ℓ + C := by
    change _ ∧ primeReciprocalSum N - ℓ ≤ C at hrecip
    linarith [hrecip.2]
  let g := characterTwist (χ ^ r) ((r : ℝ) * t)
  have hlower := hliouville q hq hqN2 (χ ^ r) ((r : ℝ) * t) htN
  rw [hℓsquare] at hlower
  have hupper := liouville_distance_le_of_le hNN g
    (OAI.TwoPointCorrelations.characterTwist_norm_le_one (χ ^ r) ((r : ℝ) * t))
  have hpowered := powered_liouville_distance_le (N := N) χ t θ hr hphase
  have hsmallSq : θ ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ (abs_nonneg θ) hsmall 2
    rwa [sq_abs, show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num] at h
  have herror : θ ^ 2 * primeReciprocalSum N ≤ (1 / 16 : ℝ) * (ℓ + C) :=
    mul_le_mul hsmallSq hrecipupper (primeReciprocalSum_nonneg N) (by norm_num)
  let D := squaredDistance (omegaPhase θ) (characterTwist χ t) N
  have hD : 0 ≤ D := OAI.TwoPointCorrelations.squaredDistance_nonneg _ _ _
    (fun n => (omegaPhase_norm θ n).le) (OAI.TwoPointCorrelations.characterTwist_norm_le_one χ t)
  change _ ≤ OAI.TwoPointCorrelations.squaredDistance liouville g (N ^ 2) at hlower
  change _ ≤ θ ^ 2 * primeReciprocalSum N + 2 * (r : ℝ) ^ 2 * D at hpowered
  have hcombined : ℓ / 80 ≤ 2 * (r : ℝ) ^ 2 * D := by
    have h := hlower.trans hupper
    change OAI.TwoPointCorrelations.squaredDistance liouville g N ≤ _ at hpowered
    dsimp only [R] at hlarge
    linarith only [h, hpowered, herror, htail, hlarge, hlogtwo, hC]
  have hrθsq : (r : ℝ) ^ 2 * θ ^ 2 ≤ 16 := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg θ)) hrθ 2
    norm_num [mul_pow, sq_abs] at h
    exact h
  have hscaled := mul_le_mul_of_nonneg_left hcombined (sq_nonneg θ)
  have hbound := mul_le_mul_of_nonneg_left hrθsq (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hD)
  change (1 / 2560 : ℝ) * θ ^ 2 * ℓ ≤ D
  nlinarith only [hscaled, hbound]

/-- The short sums at additive frequency zero satisfy the MRT estimate on the high arc. -/
theorem omegaPhase_shortExponentialIntegral_highArc (hmrt : MRTStatement) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (H : ℕ) (θ : ℝ), 10 ≤ H → H ≤ N → 4 / (N : ℝ) ≤ |θ| → |θ| ≤ 1 / 4 →
        shortExponentialIntegral (omegaPhase θ) N H 0 ≤
          C * (H : ℝ) * (N : ℝ) *
            (Real.exp (-(c * θ ^ 2 * Real.log (Real.log (N : ℝ))) / 20) + mrtShortError N H) := by
  obtain ⟨C, hC, hmrt⟩ := hmrt
  obtain ⟨c, hc, hdist⟩ := mrtDistanceLowerBound_omegaPhase
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hdist] with N hdist
  intro H θ hH hHN hθ hsmall
  exact hmrt N H hH hHN (omegaPhase θ) (omegaPhase_multiplicative θ)
    (fun n _ => (omegaPhase_norm θ n).le) _ (hdist H θ hθ hsmall) 0

end Erdos122.Tau
