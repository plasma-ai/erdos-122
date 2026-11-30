module

public import Erdos122.OmegaMoments
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic.Linarith

/-!
# A variance bound for the prime-factor count with multiplicity

The square part of an integer controls the excess of the multiplicity count
over the distinct count. Grouping integers by that square part bounds the
second moment of the excess by a constant times the cutoff.
-/

@[expose] public section

namespace Erdos122

open Finset
open scoped BigOperators

private theorem cardFactors_le_log {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.cardFactors n : ℝ) * Real.log 2 ≤ Real.log n := by
  have hpow : 2 ^ ArithmeticFunction.cardFactors n ≤ n := by
    calc
      _ = ∏ p ∈ n.primeFactors, 2 ^ n.factorization p := by
        rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
          Nat.support_factorization, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp =>
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  have hpowR : (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ (n : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  simpa only [Real.log_pow] using hlog

private theorem excess_cardFactors_le (n : ℕ) :
    0 ≤ (ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card ∧
      (ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card ≤
        2 * (ArithmeticFunction.cardFactors (Nat.floorRoot 2 n) : ℝ) := by
  have hsum : ArithmeticFunction.cardFactors (Nat.floorRoot 2 n) =
      ∑ p ∈ n.primeFactors, n.factorization p / 2 := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Nat.factorization_floorRoot,
      Finsupp.floorDiv_def, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
      Nat.support_factorization]
    rfl
  have hcount : ArithmeticFunction.cardFactors n =
      ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hlow : n.primeFactors.card ≤ ArithmeticFunction.cardFactors n := by
    rw [hcount, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp => ?_
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using hp))
  have hhigh : ArithmeticFunction.cardFactors n ≤
      n.primeFactors.card + 2 * ArithmeticFunction.cardFactors (Nat.floorRoot 2 n) := by
    rw [hcount, hsum, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ => by omega
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hlow)
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : ArithmeticFunction.cardFactors n ≤
      2 * ArithmeticFunction.cardFactors (Nat.floorRoot 2 n) + n.primeFactors.card)

private theorem sum_squarePart_rpow_le (X : ℕ) :
    (∑ n ∈ Icc 1 X, (Nat.floorRoot 2 n : ℝ) ^ (1 / 2 : ℝ)) ≤
      (X : ℝ) * ∑' s : ℕ, (s : ℝ) ^ (-(3 / 2) : ℝ) := by
  classical
  let S := Icc 1 X
  have hpos {n : ℕ} (hn : n ∈ S) : 0 < Nat.floorRoot 2 n :=
    Nat.pos_of_ne_zero (Nat.floorRoot_ne_zero.mpr ⟨by decide,
      Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩)
  have hdvd {n : ℕ} : Nat.floorRoot 2 n ^ 2 ∣ n := Nat.floorRoot_pow_dvd
  have hmaps (n : ℕ) (hn : n ∈ S) : Nat.floorRoot 2 n ∈ S := by
    have hnpos := (Finset.mem_Icc.mp hn).1
    refine Finset.mem_Icc.mpr ⟨hpos hn, ?_⟩
    exact (Nat.le_self_pow (by decide) _).trans
      ((Nat.le_of_dvd hnpos hdvd).trans (Finset.mem_Icc.mp hn).2)
  have hfiber (s : ℕ) : (S.filter (fun n => Nat.floorRoot 2 n = s)).card ≤
      X / s ^ 2 := by
    have hsub : S.filter (fun n => Nat.floorRoot 2 n = s) ⊆
        (Ioc 0 X).filter (fun n => s ^ 2 ∣ n) := by
      intro n hn
      obtain ⟨hnS, heq⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hnS), ?_⟩
      rw [← heq]
      exact hdvd
    exact (Finset.card_le_card hsub).trans_eq (Nat.Ioc_filter_dvd_card_eq_div X (s ^ 2))
  calc
    _ = ∑ s ∈ S, ∑ n ∈ S.filter (fun n => Nat.floorRoot 2 n = s),
        (Nat.floorRoot 2 n : ℝ) ^ (1 / 2 : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ s ∈ S, ((S.filter (fun n => Nat.floorRoot 2 n = s)).card : ℝ) *
        (s : ℝ) ^ (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
    _ ≤ ∑ s ∈ S, (X : ℝ) * (s : ℝ) ^ (-(3 / 2) : ℝ) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hspos : 0 < (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      have hdiv : ((S.filter (fun n => Nat.floorRoot 2 n = s)).card : ℝ) ≤
          (X : ℝ) / (s : ℝ) ^ 2 :=
        (by exact_mod_cast hfiber s : _ ≤ ((X / s ^ 2 : ℕ) : ℝ)).trans (by
          have h := Nat.cast_div_le (α := ℝ) (m := X) (n := s ^ 2)
          push_cast at h
          exact h)
      calc
        _ ≤ (X : ℝ) / (s : ℝ) ^ 2 * (s : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = _ := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_natCast,
            ← Real.rpow_sub hspos]
          norm_num
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      have hsummable := Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2) : ℝ) < -1)
      exact hsummable.sum_le_tsum S (fun s _ => by positivity)

private theorem excess_cardFactors_second_moment :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      (∑ n ∈ Icc 1 X, ((ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card) ^ 2) ≤
        K * X := by
  let K₀ := (8 / Real.log 2) ^ 2
  let T := ∑' s : ℕ, (s : ℝ) ^ (-(3 / 2) : ℝ)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK₀ : 0 ≤ K₀ := sq_nonneg _
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  refine ⟨K₀ * T + 1, by linarith [mul_nonneg hK₀ hT], fun X => ?_⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 X, K₀ * (Nat.floorRoot 2 n : ℝ) ^ (1 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      let s := Nat.floorRoot 2 n
      have hs : s ≠ 0 := Nat.floorRoot_ne_zero.mpr
        ⟨by decide, Nat.ne_of_gt (Finset.mem_Icc.mp hn).1⟩
      have hbound := (cardFactors_le_log hs).trans (Real.log_natCast_le_rpow_div s
        (show (0 : ℝ) < 1 / 4 by norm_num))
      obtain ⟨hnonneg, hexcess⟩ := excess_cardFactors_le n
      have hle : (ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card ≤
          (8 / Real.log 2) * (s : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        change (ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card ≤
          2 * (ArithmeticFunction.cardFactors s : ℝ) at hexcess
        calc
          _ ≤ (2 * (ArithmeticFunction.cardFactors s : ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hexcess hlog.le
          _ ≤ _ := by linarith
      convert pow_le_pow_left₀ hnonneg hle 2 using 1
      rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg s)]
      norm_num [K₀, s]
    _ = K₀ * (∑ n ∈ Icc 1 X, (Nat.floorRoot 2 n : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ K₀ * ((X : ℝ) * T) := mul_le_mul_of_nonneg_left (sum_squarePart_rpow_le X) hK₀
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) X]

/-- The variance of `Ω` about the prime reciprocal sum is bounded by a
constant times the cutoff times one plus that sum. -/
theorem bigOmega_variance :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      (∑ n ∈ Icc 1 X, ((ArithmeticFunction.cardFactors n : ℝ) - primeReciprocalSum X) ^ 2) ≤
        K * (X : ℝ) * (primeReciprocalSum X + 1) := by
  obtain ⟨K, hK, hsecond⟩ := excess_cardFactors_second_moment
  refine ⟨6 + 2 * K, by positivity, fun X => ?_⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 X, (2 * ((n.primeFactors.card : ℝ) - primeReciprocalSum X) ^ 2 +
        2 * ((ArithmeticFunction.cardFactors n : ℝ) - n.primeFactors.card) ^ 2) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have hd := sq_nonneg (2 * (n.primeFactors.card : ℝ) - primeReciprocalSum X -
        ArithmeticFunction.cardFactors n)
      nlinarith
    _ ≤ 6 * (X : ℝ) * primeReciprocalSum X + 2 * K * X := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [omega_variance X, hsecond X]
    _ ≤ _ := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (primeReciprocalSum_nonneg X),
        mul_nonneg (mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) X))
          (primeReciprocalSum_nonneg X), Nat.cast_nonneg (α := ℝ) X]

end Erdos122
