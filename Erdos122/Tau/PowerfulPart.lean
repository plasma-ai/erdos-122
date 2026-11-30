module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The powerful part and divisor counts

Separating the prime powers of exponent at least two leaves a coprime
squarefree factor. The square–cube representation of powerful numbers gives
a summable reciprocal majorant.
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Erdos122.Tau

/-- A positive integer is powerful when no prime occurs to exponent one. -/
def Powerful (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p, n.factorization p ≠ 1

/-- The full prime powers in `n` whose exponents are at least two. -/
def powerfulPart (n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => 2 ≤ n.factorization p)).prod (· ^ ·)

/-- The product of the primes that occur to exponent one in `n`. -/
def squarefreePart (n : ℕ) : ℕ :=
  (n.factorization.filter (fun p => ¬ 2 ≤ n.factorization p)).prod (· ^ ·)

private theorem filter_factorization_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    n.factorization.filter P ≤ n.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> omega

private theorem prod_powers_ne_zero {n : ℕ} {f : ℕ →₀ ℕ} (hf : f ≤ n.factorization) :
    f.prod (· ^ ·) ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mono hf hp)).ne_zero

theorem powerfulPart_ne_zero (n : ℕ) : powerfulPart n ≠ 0 :=
  prod_powers_ne_zero (filter_factorization_le n _)

theorem squarefreePart_ne_zero (n : ℕ) : squarefreePart n ≠ 0 :=
  prod_powers_ne_zero (filter_factorization_le n _)

theorem factorization_powerfulPart (n p : ℕ) :
    (powerfulPart n).factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  rw [powerfulPart, Nat.factorization_prod_pow_eq_self_of_le_factorization
    (filter_factorization_le n _), Finsupp.filter_apply]

theorem factorization_squarefreePart (n p : ℕ) :
    (squarefreePart n).factorization p =
      if 2 ≤ n.factorization p then 0 else n.factorization p := by
  rw [squarefreePart, Nat.factorization_prod_pow_eq_self_of_le_factorization
    (filter_factorization_le n _), Finsupp.filter_apply]
  split_ifs <;> rfl

theorem powerful_powerfulPart (n : ℕ) : Powerful (powerfulPart n) := by
  refine ⟨powerfulPart_ne_zero n, fun p => ?_⟩
  rw [factorization_powerfulPart]
  split <;> omega

theorem squarefree_squarefreePart (n : ℕ) : Squarefree (squarefreePart n) := by
  apply Nat.squarefree_of_factorization_le_one (squarefreePart_ne_zero n)
  intro p
  rw [factorization_squarefreePart]
  split <;> omega

theorem coprime_powerfulPart_squarefreePart (n : ℕ) :
    (powerfulPart n).Coprime (squarefreePart n) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have ha := (hp.dvd_iff_one_le_factorization (powerfulPart_ne_zero n)).mp hpa
  have hb := (hp.dvd_iff_one_le_factorization (squarefreePart_ne_zero n)).mp hpb
  rw [factorization_powerfulPart] at ha
  rw [factorization_squarefreePart] at hb
  by_cases h : 2 ≤ n.factorization p <;> simp [h] at ha hb

theorem powerfulPart_mul_squarefreePart {n : ℕ} (hn : 0 < n) :
    powerfulPart n * squarefreePart n = n := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (powerfulPart_ne_zero n) (squarefreePart_ne_zero n)) hn.ne'
  intro p
  rw [Nat.factorization_mul (powerfulPart_ne_zero n) (squarefreePart_ne_zero n),
    Finsupp.add_apply, factorization_powerfulPart, factorization_squarefreePart]
  split <;> simp_all

/-- The powerful and squarefree coprime factors of a positive integer are unique. -/
theorem existsUnique_powerful_squarefree {n : ℕ} (hn : 0 < n) :
    ∃! ab : ℕ × ℕ, ab.1 * ab.2 = n ∧ Powerful ab.1 ∧
      Squarefree ab.2 ∧ ab.1.Coprime ab.2 := by
  refine ⟨(powerfulPart n, squarefreePart n), ⟨powerfulPart_mul_squarefreePart hn,
    powerful_powerfulPart n, squarefree_squarefreePart n,
    coprime_powerfulPart_squarefreePart n⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, ha, hb, hcop⟩
  change a * b = n at hab
  change Powerful a at ha
  change Squarefree b at hb
  change a.Coprime b at hcop
  have haEq : a = powerfulPart n := by
    apply Nat.eq_of_factorization_eq ha.1 (powerfulPart_ne_zero n)
    intro p
    have hsum : n.factorization p = a.factorization p + b.factorization p := by
      rw [← hab, Nat.factorization_mul_apply_of_coprime hcop]
    have hb1 := hb.natFactorization_le_one p
    rw [factorization_powerfulPart]
    by_cases hap : a.factorization p = 0
    · have hnp : ¬ 2 ≤ n.factorization p := by omega
      simp [hap, hnp]
    · have ha2 : 2 ≤ a.factorization p := by
        have := ha.2 p
        omega
      have hbp : b.factorization p = 0 := by
        by_contra hbp
        have hpa : p ∈ a.primeFactors := Nat.support_factorization a ▸
          Finsupp.mem_support_iff.mpr hap
        have hpb : p ∈ b.primeFactors := Nat.support_factorization b ▸
          Finsupp.mem_support_iff.mpr hbp
        exact Finset.disjoint_left.mp hcop.disjoint_primeFactors hpa hpb
      have hnp : 2 ≤ n.factorization p := by omega
      rw [ite_eq_left hnp, hsum, hbp, add_zero]
  have hbEq : b = squarefreePart n := by
    rw [haEq] at hab
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero (powerfulPart_ne_zero n))
      (hab.trans (powerfulPart_mul_squarefreePart hn).symm)
  exact Prod.ext haEq hbEq

/-- The divisor-count function with values in the reals. -/
def tau (n : ℕ) : ℝ :=
  n.divisors.card

private theorem card_divisors_squarefree {n : ℕ} (hn : Squarefree n) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors hn.ne_zero, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hn hpPrime hpDvd]

/-- The squarefree factor contributes one factor of two per distinct prime. -/
theorem tau_powerfulPart {n : ℕ} (hn : 0 < n) :
    tau n = tau (powerfulPart n) * (2 : ℝ) ^ (squarefreePart n).primeFactors.card := by
  have h : n.divisors.card =
      (powerfulPart n).divisors.card * 2 ^ (squarefreePart n).primeFactors.card := by
    conv_lhs => rw [← powerfulPart_mul_squarefreePart hn,
      (coprime_powerfulPart_squarefreePart n).card_divisors_mul,
      card_divisors_squarefree (squarefree_squarefreePart n)]
  unfold tau
  exact_mod_cast h

/-- Each subset of prime divisors contributes a distinct divisor. -/
theorem two_pow_omega_le_tau {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ n.primeFactors.card ≤ tau n := by
  have h : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp => ?_
    have hpos : n.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
    omega
  unfold tau
  exact_mod_cast h

/-- A powerful number is a square times the cube of a squarefree number. -/
theorem Powerful.exists_sq_mul_cube {n : ℕ} (hn : Powerful n) :
    ∃ s t : ℕ, Squarefree t ∧ s ^ 2 * t ^ 3 = n := by
  let f := n.factorization.mapRange (fun k => k / 2 - k % 2) rfl
  let g := n.factorization.mapRange (fun k => k % 2) rfl
  let s := f.prod (· ^ ·)
  let t := g.prod (· ^ ·)
  have hf : f ≤ n.factorization := by
    intro p
    simp only [f, Finsupp.mapRange_apply]
    omega
  have hg : g ≤ n.factorization := by
    intro p
    simp only [g, Finsupp.mapRange_apply]
    omega
  have hs : s.factorization = f := Nat.factorization_prod_pow_eq_self_of_le_factorization hf
  have ht : t.factorization = g := Nat.factorization_prod_pow_eq_self_of_le_factorization hg
  have hs0 : s ≠ 0 := prod_powers_ne_zero hf
  have ht0 : t ≠ 0 := prod_powers_ne_zero hg
  refine ⟨s, t, Nat.squarefree_of_factorization_le_one ht0 ?_, ?_⟩
  · intro p
    rw [ht]
    simp only [g, Finsupp.mapRange_apply]
    omega
  · apply Nat.eq_of_factorization_eq
      (mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ ht0)) hn.1
    intro p
    rw [Nat.factorization_mul (pow_ne_zero _ hs0) (pow_ne_zero _ ht0),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
      Finsupp.smul_apply, hs, ht]
    simp only [f, g, Finsupp.mapRange_apply, nsmul_eq_mul]
    have := hn.2 p
    omega

/-- The reciprocal of a powerful number, extended by zero on other naturals. -/
noncomputable def powerfulReciprocal (n : ℕ) : ℝ :=
  {a | Powerful a}.indicator (fun a : ℕ => 1 / (a : ℝ)) n

private theorem reciprocal_power_sum_le {p : ℕ} {c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    (h : ∀ k : ℕ, 1 / ((k : ℝ) + 2) ^ p ≤
      c * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))) :
    (∑' k : ℕ, 1 / (k : ℝ) ^ p) ≤ 1 + c := by
  have htail : (∑' k : ℕ, 1 / ((k : ℝ) + 2) ^ p) ≤ c := by
    apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
    intro N
    calc
      _ ≤ ∑ k ∈ Finset.range N,
          c * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
        exact Finset.sum_le_sum fun k _ => h k
      _ = c * (1 - 1 / ((N : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        have ht := Finset.sum_range_sub (fun k : ℕ => -(1 / ((k : ℝ) + 1))) N
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, div_one,
          sub_neg_eq_add, add_comm] at ht
        ring_nf at ht ⊢
        rw [ht]
        ring
      _ ≤ c := by
        have hN : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hN) hc
  have hs := (Real.summable_one_div_nat_pow.mpr hp).sum_add_tsum_nat_add 2
  norm_num [Finset.sum_range_succ, Nat.cast_add, zero_pow (by omega : p ≠ 0)] at hs
  simp only [one_div] at htail ⊢
  linarith

private theorem inverse_square_step (x : ℝ) (hx : 0 ≤ x) :
    1 / (x + 2) ^ 2 ≤ 1 / (x + 1) - 1 / (x + 2) := by
  have hx1 : 0 < x + 1 := by positivity
  have hx2 : 0 < x + 2 := by positivity
  calc
    _ ≤ 1 / ((x + 1) * (x + 2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hx2.le
    _ = _ := by
      field_simp
      ring

private theorem reciprocal_square_sum_le : (∑' k : ℕ, 1 / (k : ℝ) ^ 2) ≤ 2 := by
  exact (reciprocal_power_sum_le (p := 2) (c := 1) (by decide) (by norm_num)
    (fun k => by simpa only [one_mul] using inverse_square_step k (Nat.cast_nonneg k))).trans_eq
    (by norm_num)

private theorem reciprocal_cube_sum_le : (∑' k : ℕ, 1 / (k : ℝ) ^ 3) ≤ 3 / 2 := by
  refine (reciprocal_power_sum_le (p := 3) (c := 1 / 2) (by decide) (by norm_num)
    (fun k => ?_)).trans_eq (by norm_num)
  let x := (k : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg k
  change 1 / (x + 2) ^ 3 ≤ (1 / 2) * (1 / (x + 1) - 1 / (x + 2))
  calc
    _ ≤ 1 / (2 * (x + 2) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (x + 2) ^ 3 = (x + 2) * (x + 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (1 / 2) * (1 / (x + 2) ^ 2) := (one_div_mul_one_div 2 _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_square_step x hx) (by norm_num)

private theorem powerful_reciprocal_sum :
    Summable (fun a : {n : ℕ // Powerful n} => 1 / (a.1 : ℝ)) ∧
      (∑' a : {n : ℕ // Powerful n}, 1 / (a.1 : ℝ)) ≤ 3 := by
  classical
  have h (a : {n : ℕ // Powerful n}) : ∃ st : ℕ × ℕ, st.1 ^ 2 * st.2 ^ 3 = a.1 := by
    obtain ⟨s, t, _, heq⟩ := a.2.exists_sq_mul_cube
    exact ⟨(s, t), heq⟩
  let e (a : {n : ℕ // Powerful n}) : ℕ × ℕ := (h a).choose
  have he (a : {n : ℕ // Powerful n}) : (e a).1 ^ 2 * (e a).2 ^ 3 = a.1 :=
    (h a).choose_spec
  have heInj : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    rw [← he a, ← he b, hab]
  let f (s : ℕ) := 1 / (s : ℝ) ^ 2
  let g (t : ℕ) := 1 / (t : ℝ) ^ 3
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have hg : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have hfg : Summable (fun st : ℕ × ℕ => f st.1 * g st.2) :=
    hf.mul_of_nonneg hg (fun _ => by dsimp [f]; positivity) (fun _ => by dsimp [g]; positivity)
  have heq (a : {n : ℕ // Powerful n}) : 1 / (a.1 : ℝ) = f (e a).1 * g (e a).2 := by
    rw [← he a]
    simp only [f, g, Nat.cast_mul, Nat.cast_pow, one_div, mul_inv_rev, mul_comm]
  have ha : Summable (fun a : {n : ℕ // Powerful n} => 1 / (a.1 : ℝ)) := by
    simpa only [heq, Function.comp_def] using hfg.comp_injective heInj
  refine ⟨ha, ?_⟩
  calc
    _ ≤ ∑' st : ℕ × ℕ, f st.1 * g st.2 :=
      ha.tsum_le_tsum_of_inj e heInj (fun _ _ => by dsimp [f, g]; positivity)
        (fun a => (heq a).le) hfg
    _ = (∑' s, f s) * (∑' t, g t) := (hf.tsum_mul_tsum hg hfg).symm
    _ ≤ 2 * (3 / 2) := mul_le_mul reciprocal_square_sum_le reciprocal_cube_sum_le
      (tsum_nonneg fun _ => by dsimp [g]; positivity) (by norm_num)
    _ = 3 := by norm_num

theorem summable_powerfulReciprocal : Summable powerfulReciprocal :=
  summable_subtype_iff_indicator.mp powerful_reciprocal_sum.1

theorem tsum_powerfulReciprocal_le : (∑' n : ℕ, powerfulReciprocal n) ≤ 3 := by
  change (∑' n : ℕ, {a | Powerful a}.indicator (fun a : ℕ => 1 / (a : ℝ)) n) ≤ 3
  rw [← tsum_subtype]
  exact powerful_reciprocal_sum.2

/-- The sum of reciprocals over powerful numbers greater than the cutoff tends to zero. -/
theorem tendsto_powerfulReciprocal_tail :
    Tendsto (fun A : ℕ => ∑' k : ℕ, powerfulReciprocal (k + (A + 1))) atTop (𝓝 0) :=
  (tendsto_sum_nat_add powerfulReciprocal).comp (tendsto_add_atTop_nat 1)

end Erdos122.Tau
