module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary moments of the number of distinct prime factors

Counting multiples of one prime gives the first moment. Counting common
multiples of two primes gives the second moment, with a separate diagonal
term for equal primes.
-/

@[expose] public section

namespace Erdos122

open Finset
open scoped BigOperators

local notation "P(" X ")" => Finset.filter Nat.Prime (Finset.range (X + 1))

/-- The sum of reciprocal primes up to and including `X`. -/
noncomputable def primeReciprocalSum (X : ℕ) : ℝ :=
  ∑ p ∈ P(X), (p : ℝ)⁻¹

theorem primeReciprocalSum_nonneg (X : ℕ) : 0 ≤ primeReciprocalSum X :=
  Finset.sum_nonneg fun _ _ => by positivity

private def dvdIndicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem primeFactors_card_eq_sum {X n : ℕ} (hn : n ∈ Icc 1 X) :
    (n.primeFactors.card : ℝ) = ∑ p ∈ P(X), dvdIndicator p n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  have hset : (P(X)).filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors_of_ne_zero hn0]
    constructor
    · rintro ⟨⟨_, hp⟩, hpn⟩
      exact ⟨hp, hpn⟩
    · rintro ⟨hp, hpn⟩
      exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn).trans
        (Finset.mem_Icc.mp hn).2), hp⟩, hpn⟩
  simp_rw [dvdIndicator, Finset.sum_boole, hset]

private theorem sum_dvdIndicator (X p : ℕ) :
    ∑ n ∈ Icc 1 X, dvdIndicator p n = (X / p : ℕ) := by
  have hinterval : Icc 1 X = Ioc 0 X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  simp_rw [hinterval, dvdIndicator, Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

/-- Counting multiples of each prime gives the first moment, with at most one
unit of loss per prime from rounding down. -/
private theorem omega_first_moment (X : ℕ) :
    (X : ℝ) * primeReciprocalSum X - X ≤ ∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ) := by
  have hcount : (∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ P(X), ((X / p : ℕ) : ℝ) := by
    calc
      _ = ∑ n ∈ Icc 1 X, ∑ p ∈ P(X), dvdIndicator p n :=
        Finset.sum_congr rfl fun _ hn => primeFactors_card_eq_sum hn
      _ = _ := by rw [Finset.sum_comm]; simp_rw [sum_dvdIndicator]
  have hcard : ((P(X)).card : ℝ) ≤ X := by
    have hsub : P(X) ⊆ Icc 1 X := by
      intro p hp
      obtain ⟨hpx, hprime⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hprime.pos, Nat.le_of_lt_succ (Finset.mem_range.mp hpx)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  rw [hcount]
  calc
    _ ≤ (X : ℝ) * primeReciprocalSum X - ((P(X)).card : ℝ) :=
      sub_le_sub_left hcard _
    _ = ∑ p ∈ P(X), ((X : ℝ) * (p : ℝ)⁻¹ - 1) := by
      simp [primeReciprocalSum, Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => ?_
      have h := Nat.lt_floor_add_one ((X : ℝ) / (p : ℝ))
      rw [Nat.floor_div_eq_div] at h
      rw [← div_eq_mul_inv]
      linarith

private theorem sum_dvdIndicator_mul_le {X p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ Icc 1 X, dvdIndicator p n * dvdIndicator q n ≤
      (X : ℝ) * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) + if p = q then (X : ℝ) * (q : ℝ)⁻¹ else 0 := by
  by_cases heq : p = q
  · subst q
    have hidempotent (n : ℕ) : dvdIndicator p n * dvdIndicator p n = dvdIndicator p n := by
      unfold dvdIndicator
      split <;> simp
    simp_rw [hidempotent, sum_dvdIndicator]
    simp only [ite_true]
    have h := Nat.cast_div_le (α := ℝ) (m := X) (n := p)
    rw [div_eq_mul_inv] at h
    exact h.trans (le_add_of_nonneg_left (by positivity))
  · have hpair (n : ℕ) : dvdIndicator p n * dvdIndicator q n = dvdIndicator (p * q) n := by
      have hdvd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
          fun h => Nat.Prime.dvd_mul_of_dvd_ne heq hp hq h.1 h.2⟩
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;>
        simp [dvdIndicator, hdvd, hpn, hqn]
    simp_rw [hpair, sum_dvdIndicator, ite_eq_right heq, add_zero]
    simpa only [Nat.cast_mul, div_eq_mul_inv, mul_inv] using
      (Nat.cast_div_le (α := ℝ) (m := X) (n := p * q))

/-- The diagonal pairs contribute at most `X A` and the remaining pairs at
most `X A²`, where `A` is the prime reciprocal sum. -/
private theorem omega_second_moment (X : ℕ) :
    ∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ) ^ 2 ≤
      (X : ℝ) * primeReciprocalSum X ^ 2 + (X : ℝ) * primeReciprocalSum X := by
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ p ∈ P(X), ∑ q ∈ P(X), dvdIndicator p n * dvdIndicator q n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [primeFactors_card_eq_sum hn, pow_two, Finset.sum_mul_sum]
    _ = ∑ p ∈ P(X), ∑ q ∈ P(X), ∑ n ∈ Icc 1 X, dvdIndicator p n * dvdIndicator q n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ p ∈ P(X), ∑ q ∈ P(X), ((X : ℝ) * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹) +
        if p = q then (X : ℝ) * (q : ℝ)⁻¹ else 0) :=
      Finset.sum_le_sum fun _ hp => Finset.sum_le_sum fun _ hq =>
        sum_dvdIndicator_mul_le (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [primeReciprocalSum, pow_two, Finset.sum_mul_sum]
        simp_rw [← Finset.mul_sum]
      · rw [primeReciprocalSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => Finset.sum_ite_eq_of_mem _ _ _ hp

/-- The variance of `ω` about the prime reciprocal sum is at most three times
the cutoff times that sum. -/
theorem omega_variance (X : ℕ) :
    ∑ n ∈ Icc 1 X, ((n.primeFactors.card : ℝ) - primeReciprocalSum X) ^ 2 ≤
      3 * (X : ℝ) * primeReciprocalSum X := by
  let A := primeReciprocalSum X
  have hfirst := mul_le_mul_of_nonneg_left (omega_first_moment X)
    (show 0 ≤ 2 * A from mul_nonneg (by norm_num) (primeReciprocalSum_nonneg X))
  have hsecond := omega_second_moment X
  change ∑ n ∈ Icc 1 X, ((n.primeFactors.card : ℝ) - A) ^ 2 ≤ 3 * (X : ℝ) * A
  calc
    _ = ∑ n ∈ Icc 1 X,
        ((n.primeFactors.card : ℝ) ^ 2 - (2 * A) * (n.primeFactors.card : ℝ) + A ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = (∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ) ^ 2) -
          (2 * A) * (∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ)) + (X : ℝ) * A ^ 2 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul,
        Nat.card_Icc]
    _ ≤ _ := by
      change (2 * A) * ((X : ℝ) * A - X) ≤
        (2 * A) * (∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ)) at hfirst
      change ∑ n ∈ Icc 1 X, (n.primeFactors.card : ℝ) ^ 2 ≤
        (X : ℝ) * A ^ 2 + (X : ℝ) * A at hsecond
      linarith

end Erdos122
