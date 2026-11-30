module

public import Erdos122.OmegaMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev

/-!
# The elementary prime reciprocal estimate

The bounds on the sum of logarithms, together with the Chebyshev upper bound,
control the sum of `Λ(n) / n`. The nonprime powers contribute a bounded amount.
Abel summation then gives the prime reciprocal estimate.
-/

@[expose] public section

namespace Erdos122.Tau

open Finset MeasureTheory
open scoped ArithmeticFunction.vonMangoldt BigOperators

private noncomputable def mangoldtWeight (n : ℕ) : ℝ := Λ n / n

private noncomputable def primeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log n / n else 0

private noncomputable def mangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, mangoldtWeight n

private noncomputable def primeLogSum (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, primeWeight n

/-- Count the positive multiples of each divisor in the logarithm sum. -/
private theorem sum_log_eq_sum_mangoldt_mul_div (N : ℕ) :
    (∑ n ∈ Ioc 0 N, Real.log n) = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      have hn' := mem_Ioc.mp hn
      exact ⟨fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn'.1, (Nat.le_of_dvd hn'.1 h.1).trans hn'.2⟩, h.1⟩,
        fun h => ⟨h.2, hn'.1.ne'⟩⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

/-- Replacing the natural quotient by the real quotient costs at most `ψ(N)`. -/
private theorem mangoldtSum_nat_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 1 ≤ mangoldtSum N ∧
      mangoldtSum N ≤ Real.log (N : ℝ) + (Real.log 4 + 4) := by
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hscaled : (N : ℝ) * mangoldtSum N =
      ∑ d ∈ Ioc 0 N, Λ d * ((N : ℝ) / d) := by
    rw [mangoldtSum, Nat.floor_natCast, mul_sum]
    exact sum_congr rfl fun _ _ => by unfold mangoldtWeight; ring
  have hlower : (∑ n ∈ Ioc 0 N, Real.log n) ≤ (N : ℝ) * mangoldtSum N := by
    rw [sum_log_eq_sum_mangoldt_mul_div, hscaled]
    exact sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hupper : (N : ℝ) * mangoldtSum N ≤
      (∑ n ∈ Ioc 0 N, Real.log n) + Chebyshev.psi N := by
    rw [hscaled, sum_log_eq_sum_mangoldt_mul_div, Chebyshev.psi, Nat.floor_natCast,
      ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_add_one]
    refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
    simpa only [Nat.floor_div_eq_div] using
      (Nat.lt_floor_add_one ((N : ℝ) / d)).le
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · have h := (Real.le_sum_log_nat (N := N)).trans hlower
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [h]
  · have h := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
    have hlog : (∑ n ∈ Ioc 0 N, Real.log n) ≤ (N : ℝ) * Real.log N := by
      simpa only [Nat.floor_natCast] using Real.sum_log_le' hNreal
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [h, hlog, hupper]

private theorem mangoldtSum_bounds {x : ℝ} (hx : 2 ≤ x) :
    Real.log x - 2 ≤ mangoldtSum x ∧
      mangoldtSum x ≤ Real.log x + (Real.log 4 + 4) := by
  let N := ⌊x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using (show (1 : ℝ) ≤ x by linarith))
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hs : mangoldtSum x = mangoldtSum N := by simp [mangoldtSum, N]
  have hlogle := Real.log_le_log (show 0 < (N : ℝ) by linarith) hNle
  have hlogge : Real.log x ≤ Real.log N + 1 := by
    have hquot : x / N ≤ 2 := (div_le_iff₀ (by linarith)).2 (by
      have h := Nat.lt_floor_add_one x
      change x < (N : ℝ) + 1 at h
      linarith)
    have h := Real.log_le_sub_one_of_pos (div_pos (show 0 < x by linarith)
      (show 0 < (N : ℝ) by linarith))
    rw [Real.log_div (by linarith : x ≠ 0) (by linarith : (N : ℝ) ≠ 0)] at h
    linarith
  rw [hs]
  obtain ⟨hl, hu⟩ := mangoldtSum_nat_bounds hN
  exact ⟨by linarith, by linarith⟩

private noncomputable def nonprimeMangoldt (n : ℕ) : ℝ :=
  if n.Prime then 0 else Λ n

private theorem sum_nonprimeMangoldt (x : ℝ) :
    (∑ n ∈ Icc 0 ⌊x⌋₊, nonprimeMangoldt n) = Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, sum_filter, ← add_sum_Ioc_eq_sum_Icc]
  · simp only [nonprimeMangoldt, Nat.not_prime_zero, ArithmeticFunction.map_zero,
      ite_false, zero_add]
    exact sum_congr rfl fun n _ => by by_cases hn : n.Prime <;> simp [hn]
  · exact Nat.zero_le _

private theorem mangoldtSum_sub_primeLogSum_eq {x : ℝ} (hx : 2 ≤ x) :
    mangoldtSum x - primeLogSum x =
      (Chebyshev.psi x - Chebyshev.theta x) / x +
        ∫ t in 2..x, (Chebyshev.psi t - Chebyshev.theta t) / t ^ 2 := by
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 2 x) :
      DifferentiableAt ℝ (fun y : ℝ => y⁻¹) t :=
    (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).differentiableAt
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc 2 x) := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have h := (show t ≠ 0 by linarith [ht.1])
    fun_prop (disch := positivity)
  have h := sum_mul_eq_sub_integral_mul₁ nonprimeMangoldt
    (by simp [nonprimeMangoldt]) (by simp [nonprimeMangoldt]) x hdiff hint
  simp_rw [sum_nonprimeMangoldt, deriv_inv'] at h
  rw [← intervalIntegral.integral_of_le hx] at h
  convert h using 1
  · rw [mangoldtSum, primeLogSum, ← sum_sub_distrib, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime <;>
      simp [mangoldtWeight, primeWeight, nonprimeMangoldt, hn,
        ArithmeticFunction.vonMangoldt_apply_prime, div_eq_inv_mul]
  · rw [show (fun t : ℝ => (-(t ^ 2)⁻¹) * (Chebyshev.psi t - Chebyshev.theta t)) =
          (fun t : ℝ => -((Chebyshev.psi t - Chebyshev.theta t) / t ^ 2)) by
          funext t; ring, intervalIntegral.integral_neg]
    ring

private theorem exists_mangoldtSum_sub_primeLogSum_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → 0 ≤ mangoldtSum x - primeLogSum x ∧
      mangoldtSum x - primeLogSum x ≤ C := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hCnonneg : 0 ≤ C := by simpa using hC 1
  refine ⟨3 * C, by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · rw [mangoldtSum_sub_primeLogSum_eq hx]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by linarith))
      (intervalIntegral.integral_nonneg hx fun t ht =>
        div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (sq_nonneg t))
  · have hxs : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
    have hpoint : (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C := by
      apply (div_le_iff₀ (by linarith : 0 < x)).2
      exact (hC x).trans (mul_le_mul_of_nonneg_left hxs hCnonneg)
    have hzero : (0 : ℝ) ∉ Set.uIcc 2 x := by
      rw [Set.uIcc_of_le hx]
      norm_num
    have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) volume 2 x := by
      apply ContinuousOn.intervalIntegrable
      exact fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl
        (ne_of_mem_of_not_mem ht hzero))).continuousWithinAt
    have hcomparison (t : ℝ) (ht : t ∈ Set.Ioc 2 x) :
        ‖(Chebyshev.psi t - Chebyshev.theta t) / t ^ 2‖ ≤ C * t ^ (-(3 / 2) : ℝ) := by
      have ht0 : 0 < t := by linarith [ht.1]
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
        (sq_nonneg t)), show (-(3 / 2) : ℝ) = 1 / 2 - (2 : ℕ) by norm_num,
        Real.rpow_sub_natCast ht0.ne', ← Real.sqrt_eq_rpow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hC t) (sq_nonneg t)
    have hmodel : (∫ t in 2..x, t ^ (-(3 / 2) : ℝ)) ≤ 2 := by
      rw [integral_rpow (Or.inr ⟨by norm_num, hzero⟩)]
      norm_num
      have hbound : (2 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      have hnonneg : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
      linarith
    have hintegral := intervalIntegral.norm_integral_le_of_norm_le hx
      (Filter.Eventually.of_forall hcomparison) (hpow.const_mul C)
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at hintegral
    have herror := (le_abs_self _).trans hintegral |>.trans
      (mul_le_mul_of_nonneg_left hmodel hCnonneg)
    rw [mangoldtSum_sub_primeLogSum_eq hx]
    linarith

private theorem exists_primeLogSum_sub_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → |primeLogSum x - Real.log x| ≤ C := by
  obtain ⟨C, hCnonneg, hC⟩ := exists_mangoldtSum_sub_primeLogSum_bounds
  have hlog4 : 0 ≤ Real.log 4 := by positivity
  refine ⟨C + Real.log 4 + 4, by positivity, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [(mangoldtSum_bounds hx).1, (hC x hx).2]
  · linarith [(mangoldtSum_bounds hx).2, (hC x hx).1]

private theorem sum_primeWeight (x : ℝ) :
    (∑ n ∈ Icc 0 ⌊x⌋₊, primeWeight n) = primeLogSum x := by
  rw [primeLogSum, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp [primeWeight]

private theorem primeReciprocalSum_floor_eq {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum ⌊x⌋₊ = (Real.log x)⁻¹ * primeLogSum x +
      ∫ t in 2..x, (t⁻¹ / Real.log t ^ 2) * primeLogSum t := by
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc 2 x) :
      DifferentiableAt ℝ (fun y => (Real.log y)⁻¹) t := by
    apply Real.differentiableAt_inv_log <;> linarith [ht.1]
  have hint : IntegrableOn (deriv (fun t => (Real.log t)⁻¹)) (Set.Icc 2 x) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht => ContinuousAt.continuousWithinAt ?_
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    fun_prop (disch := positivity)
  have h := sum_mul_eq_sub_integral_mul₁ primeWeight
    (by simp [primeWeight]) (by simp [primeWeight]) x hdiff hint
  simp_rw [sum_primeWeight, Real.deriv_inv_log] at h
  rw [← intervalIntegral.integral_of_le hx] at h
  convert h using 1
  · rw [primeReciprocalSum, sum_filter, Nat.range_succ_eq_Icc_zero]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · have hlog := (Real.log_pos (show (1 : ℝ) < (n : ℝ) by exact_mod_cast hn.one_lt)).ne'
      simp only [hn, ite_true, primeWeight]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hlog, one_mul]
    · simp [primeWeight, hn]
  · simp only [neg_div, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add]

/-- The elementary Mertens estimate, with an absolute bounded error at every real cutoff
at least two. -/
theorem exists_primeReciprocalSum_floor_sub_log_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |primeReciprocalSum ⌊x⌋₊ - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, hCnonneg, hC⟩ := exists_primeLogSum_sub_log_le
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|1 - Real.log (Real.log 2)| + 2 * C * (Real.log 2)⁻¹, by positivity,
    fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  let k (t : ℝ) : ℝ := t⁻¹ / Real.log t ^ 2
  have hcont : ContinuousOn k (Set.Icc 2 x) := by
    intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    apply ContinuousAt.continuousWithinAt
    unfold k
    fun_prop (disch := positivity)
  have hkernel : IntervalIntegrable k volume 2 x := ContinuousOn.intervalIntegrable_of_Icc hx hcont
  have hweighted : IntervalIntegrable (fun t => k t * primeLogSum t) volume 2 x := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    simpa only [sum_primeWeight] using
      integrableOn_mul_sum_Icc (m := 0) primeWeight (by norm_num : (0 : ℝ) ≤ 2)
        hcont.integrableOn_Icc
  have hmain : ContinuousOn (fun t : ℝ => t⁻¹ / Real.log t) (Set.Icc 2 x) := by
    intro t ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    apply ContinuousAt.continuousWithinAt
    fun_prop
  have hboundary : |(Real.log x)⁻¹ * (primeLogSum x - Real.log x)| ≤ C * (Real.log 2)⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlogx.le), mul_comm]
    exact mul_le_mul (hC x hx)
      (inv_anti₀ hlogtwo (Real.log_le_log (by norm_num) hx))
      (inv_nonneg.mpr hlogx.le) hCnonneg
  have hcomparison (t : ℝ) (ht : t ∈ Set.Ioc 2 x) :
      ‖k t * primeLogSum t - t⁻¹ / Real.log t‖ ≤ C * k t := by
    have ht2 : 2 ≤ t := ht.1.le
    have htlog : 0 < Real.log t := Real.log_pos (by linarith)
    have hknonneg : 0 ≤ k t := by unfold k; positivity
    have hcancel : t⁻¹ / Real.log t = k t * Real.log t := by
      unfold k
      field_simp
    rw [hcancel, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hknonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC t ht2) hknonneg
  have hintegral := intervalIntegral.norm_integral_le_of_norm_le hx
    (Filter.Eventually.of_forall hcomparison) (hkernel.const_mul C)
  change ‖∫ t in 2..x, k t * primeLogSum t - t⁻¹ / Real.log t‖ ≤
    ∫ t in 2..x, C * (t⁻¹ / Real.log t ^ 2) at hintegral
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
    integral_inv_div_log_sq (by norm_num) hx1] at hintegral
  have herr := hintegral.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (inv_nonneg.mpr hlogx.le)) hCnonneg)
  have hdecomp : primeReciprocalSum ⌊x⌋₊ - Real.log (Real.log x) =
      (1 - Real.log (Real.log 2)) + (Real.log x)⁻¹ * (primeLogSum x - Real.log x) +
        ∫ t in 2..x, k t * primeLogSum t - t⁻¹ / Real.log t := by
    rw [primeReciprocalSum_floor_eq hx, intervalIntegral.integral_sub hweighted
      (ContinuousOn.intervalIntegrable_of_Icc hx hmain), integral_inv_div_log (by norm_num) hx1,
      mul_sub, inv_mul_cancel₀ hlogx.ne']
    dsimp [k]
    ring
  rw [hdecomp]
  let base := 1 - Real.log (Real.log 2)
  let boundary := (Real.log x)⁻¹ * (primeLogSum x - Real.log x)
  let error := ∫ t in 2..x, k t * primeLogSum t - t⁻¹ / Real.log t
  calc
    |base + boundary + error| ≤ |base + boundary| + |error| :=
      abs_add_le (base + boundary) error
    _ ≤ |base| + |boundary| + |error| :=
      add_le_add (abs_add_le base boundary) (le_refl |error|)
    _ ≤ |base| + C * (Real.log 2)⁻¹ + C * (Real.log 2)⁻¹ :=
      add_le_add (add_le_add (le_refl |base|) hboundary) herr
    _ = _ := by dsimp only [base]; ring

/-- The sum of reciprocal primes up to a natural cutoff differs from its double logarithm
by a bounded amount. -/
theorem exists_primeReciprocalSum_sub_log_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      |primeReciprocalSum N - Real.log (Real.log (N : ℝ))| ≤ C := by
  obtain ⟨C, hCnonneg, hC⟩ := exists_primeReciprocalSum_floor_sub_log_log_le
  exact ⟨C, hCnonneg, fun N hN => by
    simpa only [Nat.floor_natCast] using hC (N : ℝ) (by exact_mod_cast hN)⟩

end Erdos122.Tau
