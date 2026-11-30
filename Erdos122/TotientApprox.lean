module

public import Erdos122.DivisorAverages
public import Erdos122.RatioApprox
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Periodic approximations to the totient ratio

Truncating Euler's product at small primes leaves a summable mean error.
The mean of the negative logarithm bounds the frequency of small ratios.
-/

@[expose] public section

open Finset

namespace Erdos122

private noncomputable def primeFactor (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹

private theorem primeFactor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < primeFactor p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')

private theorem primeFactor_le_one (p : ℕ) : primeFactor p ≤ 1 := by
  exact sub_le_self _ (by positivity)

private theorem totient_ratio_eq_prod {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, primeFactor p := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr (by simpa [primeFactor, mul_comm] using h)

private def smallPrimes (P : ℕ) : Finset ℕ := (range (P + 1)).filter Nat.Prime

private noncomputable def totientTrunc (P n : ℕ) : ℝ :=
  ∏ p ∈ (smallPrimes P).filter (fun p => p ∣ n), primeFactor p

private theorem totientTrunc_pos (P n : ℕ) : 0 < totientTrunc P n := by
  apply prod_pos
  intro p hp
  exact primeFactor_pos (mem_filter.mp (mem_filter.mp hp).1).2.two_le

private theorem totientTrunc_periodic (P : ℕ) :
    Function.Periodic (totientTrunc P) (∏ p ∈ smallPrimes P, p) := by
  intro n
  unfold totientTrunc
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, (Nat.dvd_add_iff_left (dvd_prod_of_mem id hp)).mpr hdvd⟩
  · rintro ⟨hp, hdvd⟩
    exact ⟨hp, (Nat.dvd_add_iff_left (dvd_prod_of_mem id hp)).mp hdvd⟩

private theorem one_sub_primeProduct_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    1 - (∏ p ∈ S, primeFactor p) ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h1 : primeFactor a ≤ 1 := primeFactor_le_one a
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (mem_insert_of_mem hp)
    have hprod : ∏ p ∈ S, primeFactor p ≤ 1 :=
      prod_le_one₀ (fun p hp => (primeFactor_pos (hS' p hp)).le)
        (fun p _ => primeFactor_le_one p)
    rw [prod_insert ha, sum_insert ha]
    calc
      _ = (a : ℝ)⁻¹ + primeFactor a * (1 - ∏ p ∈ S, primeFactor p) := by
        unfold primeFactor
        ring
      _ ≤ _ := add_le_add_right
        ((mul_le_of_le_one_left (sub_nonneg.mpr hprod) h1).trans (ih hS')) _

private theorem totientTrunc_error (P : ℕ) {n : ℕ} (hn : 0 < n) :
    |(n.totient : ℝ) / n - totientTrunc P n| ≤
      ∑ p ∈ n.primeFactors.filter (fun p => P < p), (p : ℝ)⁻¹ := by
  have htrunc : (smallPrimes P).filter (fun p => p ∣ n) =
      n.primeFactors.filter (fun p => p ≤ P) := by
    ext p
    simp [smallPrimes, Nat.mem_primeFactors, hn.ne']
    tauto
  let S := n.primeFactors.filter (fun p => p ≤ P)
  let T := n.primeFactors.filter (fun p => P < p)
  have hpS : ∀ p ∈ S, 2 ≤ p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hpT : ∀ p ∈ T, 2 ≤ p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hsplit : (∏ p ∈ S, primeFactor p) * (∏ p ∈ T, primeFactor p) =
      ∏ p ∈ n.primeFactors, primeFactor p := by
    simpa [S, T, not_le] using
      prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ P) primeFactor
  have hS0 : 0 ≤ ∏ p ∈ S, primeFactor p :=
    prod_nonneg (fun p hp => (primeFactor_pos (hpS p hp)).le)
  have hS1 : ∏ p ∈ S, primeFactor p ≤ 1 :=
    prod_le_one₀ (fun p hp => (primeFactor_pos (hpS p hp)).le) (fun p _ => primeFactor_le_one p)
  have hT1 : ∏ p ∈ T, primeFactor p ≤ 1 :=
    prod_le_one₀ (fun p hp => (primeFactor_pos (hpT p hp)).le) (fun p _ => primeFactor_le_one p)
  rw [totient_ratio_eq_prod hn, totientTrunc, htrunc, ← hsplit]
  change |(∏ p ∈ S, primeFactor p) * (∏ p ∈ T, primeFactor p) -
    (∏ p ∈ S, primeFactor p)| ≤ ∑ p ∈ T, (p : ℝ)⁻¹
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_right hS0 hT1)), neg_sub, ← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hT1) hS1).trans (one_sub_primeProduct_le T hpT)

private theorem neg_log_primeFactor_le {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (primeFactor p) ≤ 2 * (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  calc
    -Real.log (primeFactor p) ≤ (primeFactor p)⁻¹ - 1 := by
      linarith [Real.one_sub_inv_le_log_of_pos (primeFactor_pos hp)]
    _ = 1 / ((p : ℝ) - 1) := by
      simp only [primeFactor, ← one_div]
      rw [show 1 - (1 : ℝ) / p = ((p : ℝ) - 1) / p by field_simp,
        one_div_div]
      field_simp
      ring
    _ ≤ 2 * (p : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hp1 hp0).mpr
      linarith

private theorem neg_log_totient_ratio_le {n : ℕ} (hn : 0 < n) :
    -Real.log ((n.totient : ℝ) / n) ≤ 2 * ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  rw [totient_ratio_eq_prod hn, Real.log_prod
    (fun _ hp => (primeFactor_pos (Nat.prime_of_mem_primeFactors hp).two_le).ne'),
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact sum_le_sum fun _ hp => neg_log_primeFactor_le (Nat.prime_of_mem_primeFactors hp).two_le

private theorem sum_tail_primeFactors_le (K N : ℕ) (hK : 0 < K) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => K < p), (p : ℝ)⁻¹) ≤
      (N : ℝ) * (K : ℝ)⁻¹ := by
  classical
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ Ioc K N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun n hn => ?_
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpn, hpK⟩ := mem_filter.mp hp
        exact mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨hpK, (Nat.le_of_mem_primeFactors hpn).trans (mem_Icc.mp hn).2⟩,
            Nat.dvd_of_mem_primeFactors hpn⟩
      · intro p _ _
        positivity
    _ ≤ (N : ℝ) * ∑ p ∈ Ioc K N, (p : ℝ)⁻¹ / (p : ℝ) :=
      sum_weighted_multiples_le N (Ioc K N) _ (by intro p hp; positivity)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv, ← pow_two]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le K N hK) (Nat.cast_nonneg N)

/-- Euler products over finitely many small primes approximate the totient ratio in mean. -/
theorem totient_periodicApprox : PeriodicApprox (fun n => (n.totient : ℝ)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
  have hKpos : (0 : ℝ) < K := (inv_pos.mpr hε).trans hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  have hKinv : (K : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hKpos hε).2 hK.le
  refine ⟨∏ p ∈ smallPrimes K, p, totientTrunc K, ?_, totientTrunc_periodic K,
    fun n => (totientTrunc_pos K n).le, fun N => ?_⟩
  · exact prod_pos fun _ hp => (mem_filter.mp hp).2.pos
  · calc
      _ ≤ ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => K < p), (p : ℝ)⁻¹ :=
        sum_le_sum fun _ hn => totientTrunc_error K (mem_Icc.mp hn).1
      _ ≤ (N : ℝ) * (K : ℝ)⁻¹ := sum_tail_primeFactors_le K N hKnat
      _ = (K : ℝ)⁻¹ * (N : ℝ) := mul_comm ..
      _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_right hKinv (Nat.cast_nonneg N)

private theorem sum_neg_log_totient_ratio_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, -Real.log ((n.totient : ℝ) / n)) ≤ 2 * (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, 2 * ∑ p ∈ n.primeFactors.filter (fun p => 1 < p), (p : ℝ)⁻¹ := by
      refine sum_le_sum fun n hn => ?_
      rw [filter_true_of_mem (fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt)]
      exact neg_log_totient_ratio_le (mem_Icc.mp hn).1
    _ = 2 * ∑ n ∈ Icc 1 N, ∑ p ∈ n.primeFactors.filter (fun p => 1 < p), (p : ℝ)⁻¹ :=
      (mul_sum ..).symm
    _ ≤ _ := by
      have h := sum_tail_primeFactors_le 1 N Nat.one_pos
      simpa using mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)

/-- The proportion of small totient ratios tends uniformly to zero with the threshold. -/
theorem totient_smallRatioTail : SmallRatioTail (fun n => (n.totient : ℝ)) := by
  classical
  intro ε hε
  let M : ℝ := 2 / ε
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := Real.exp (-M)
  refine ⟨δ, Real.exp_pos _, 0, fun N _ => ?_⟩
  let B := (Icc 1 N).filter (fun (n : ℕ) => (n.totient : ℝ) < δ * (n : ℝ))
  change (B.card : ℝ) ≤ ε * (N : ℝ)
  have hcount : M * (B.card : ℝ) ≤ 2 * (N : ℝ) := calc
    _ = ∑ _n ∈ B, M := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ B, -Real.log ((n.totient : ℝ) / n) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnN, hnδ⟩ := mem_filter.mp hn
      have hnpos : 0 < n := (mem_Icc.mp hnN).1
      have hncast : (0 : ℝ) < n := Nat.cast_pos.mpr hnpos
      have hφpos : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hnpos)
      have hlog := Real.log_lt_log (div_pos hφpos hncast) ((div_lt_iff₀ hncast).mpr hnδ)
      rw [show δ = Real.exp (-M) from rfl, Real.log_exp] at hlog
      linarith
    _ ≤ ∑ n ∈ Icc 1 N, -Real.log ((n.totient : ℝ) / n) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro n hn _
      apply neg_nonneg.mpr
      refine Real.log_nonpos (by positivity) ?_
      have hncast : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp hn).1
      exact (div_le_one hncast).mpr (Nat.cast_le.mpr (Nat.totient_le n))
    _ ≤ _ := sum_neg_log_totient_ratio_le N
  have hcancel : M * (ε * (N : ℝ)) = 2 * (N : ℝ) := by
    dsimp [M]
    field_simp
  exact le_of_mul_le_mul_left (hcount.trans_eq hcancel.symm) hM

end Erdos122
