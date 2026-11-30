module

public import Erdos122.Tau.MRTStatement
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-indicator estimates for the low arc

The Chinese remainder theorem compares joint prime-divisibility indicators
on an interval with their product densities. The finite product estimate
controls the error from retaining only low-degree terms of the phase.
-/

@[expose] public section

namespace Erdos122.Tau

open Finset
open scoped BigOperators ComplexConjugate

private theorem card_congruence_interval {a b q : ℕ} (hab : a ≤ b) (hq : 0 < q) (v : ℕ) :
    |(((Ico a b).filter fun n => n ≡ v [MOD q]).card : ℝ) - ((b : ℝ) - a) / q| ≤ 1 := by
  let u : ℚ := ((a : ℚ) - v) / q
  let w : ℚ := ((b : ℚ) - v) / q
  have huw : u ≤ w := by
    dsimp [u, w]
    gcongr
  have hcard := Nat.Ico_filter_modEq_card a b hq v
  change ((_ : ℕ) : ℤ) = max (⌈w⌉ - ⌈u⌉) 0 at hcard
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono huw))] at hcard
  have hcast : (((Ico a b).filter fun n => n ≡ v [MOD q]).card : ℚ) =
      (⌈w⌉ : ℚ) - (⌈u⌉ : ℚ) := by exact_mod_cast hcard
  have hsub : w - u = ((b : ℚ) - a) / q := by
    dsimp [u, w]
    rw [← sub_div]
    congr 1
    ring
  have h : |(((Ico a b).filter fun n => n ≡ v [MOD q]).card : ℚ) -
      ((b : ℚ) - a) / q| ≤ 1 := by
    rw [hcast, ← hsub, abs_le]
    constructor <;> linarith [Int.le_ceil u, Int.le_ceil w,
      Int.ceil_lt_add_one u, Int.ceil_lt_add_one w]
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hc

private theorem modEq_prod_primes_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (n v : ℕ) :
    n ≡ v [MOD ∏ p ∈ s, p] ↔ ∀ p ∈ s, n ≡ v [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p s hp ih =>
    have hprime : p.Prime := hs p (mem_insert_self _ _)
    have ht : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes hprime (ht r hr)).mpr (fun h => hp (h ▸ hr))
    rw [prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih ht, forall_mem_insert]

/-- Joint congruences with distinct prime moduli have the expected density,
with an error of at most one in the count over an integer interval. -/
theorem card_joint_prime_congruences {a b : ℕ} (hab : a ≤ b) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) (r : ℕ → ℕ) :
    |(((Ico a b).filter fun n => ∀ p ∈ s, n ≡ r p [MOD p]).card : ℝ) -
      ((b : ℝ) - a) * ∏ p ∈ s, (p : ℝ)⁻¹| ≤ 1 := by
  classical
  have hcop : Set.Pairwise (↑s : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq
  let v := Nat.chineseRemainderOfFinset r id s (fun p hp => (hs p hp).ne_zero) hcop
  have hf : (Ico a b).filter (fun n => ∀ p ∈ s, n ≡ r p [MOD p]) =
      (Ico a b).filter (fun n => n ≡ (v : ℕ) [MOD ∏ p ∈ s, p]) := by
    apply filter_congr
    intro n _
    rw [modEq_prod_primes_iff hs]
    exact forall₂_congr fun p hp => ⟨fun hn => hn.trans (v.prop p hp).symm,
      fun hn => hn.trans (v.prop p hp)⟩
  rw [hf, Finset.prod_inv_distrib, ← Nat.cast_prod, ← div_eq_mul_inv]
  exact card_congruence_interval hab (prod_pos fun p hp => (hs p hp).pos) v

/-- Products of weighted residue indicators have the corresponding product
mean, with an error bounded by the product of the local absolute masses. -/
theorem norm_sum_weighted_prime_congruences_sub {a b : ℕ} (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (R : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) :
    ‖(∑ n ∈ Ico a b, ∏ p ∈ s, ∑ v ∈ R p, if n ≡ v [MOD p] then w p v else 0) -
      ((b : ℂ) - a) * ∏ p ∈ s, (∑ v ∈ R p, w p v) / (p : ℂ)‖ ≤
        ∏ p ∈ s, ∑ v ∈ R p, ‖w p v‖ := by
  classical
  let c (r : ∀ p ∈ s, ℕ) : ℂ := ∏ p ∈ s.attach, w p.1 (r p.1 p.2)
  let v (r : ∀ p ∈ s, ℕ) (p : ℕ) : ℕ := if h : p ∈ s then r p h else 0
  let N (r : ∀ p ∈ s, ℕ) := ((Ico a b).filter fun n => ∀ p ∈ s, n ≡ v r p [MOD p]).card
  let L : ℂ := ((b : ℂ) - a) * ∏ p ∈ s, (p : ℂ)⁻¹
  have hprod (n : ℕ) (r : ∀ p ∈ s, ℕ) :
      (∏ p ∈ s.attach, if n ≡ r p.1 p.2 [MOD p.1] then w p.1 (r p.1 p.2) else 0) =
        if ∀ p ∈ s, n ≡ v r p [MOD p] then c r else 0 := by
    rw [Finset.prod_ite_zero]
    have hcond : (∀ p ∈ s.attach, n ≡ r p.1 p.2 [MOD p.1]) ↔
        ∀ p ∈ s, n ≡ v r p [MOD p] := by
      simp only [mem_attach, true_implies, Subtype.forall]
      exact forall₂_congr fun p hp => by simp [v, hp]
    simp only [hcond, c]
  have hsum : (∑ n ∈ Ico a b, ∏ p ∈ s, ∑ x ∈ R p, if n ≡ x [MOD p] then w p x else 0) =
      ∑ r ∈ s.pi R, (N r : ℂ) * c r := by
    simp_rw [prod_sum, hprod]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [← sum_filter]
    simp [N, nsmul_eq_mul]
  have hmean : ((b : ℂ) - a) * (∏ p ∈ s, (∑ x ∈ R p, w p x) / (p : ℂ)) =
      ∑ r ∈ s.pi R, L * c r := by
    rw [← mul_sum]
    change _ = L * ∑ r ∈ s.pi R, ∏ p ∈ s.attach, w p.1 (r p.1 p.2)
    rw [← prod_sum]
    simp only [div_eq_mul_inv, prod_mul_distrib, L]
    ring
  have hmass : ∏ p ∈ s, ∑ x ∈ R p, ‖w p x‖ = ∑ r ∈ s.pi R, ‖c r‖ := by
    rw [prod_sum]
    simp only [c, norm_prod]
  rw [hsum, hmean, hmass, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← sub_mul, norm_mul]
  have hcrt := card_joint_prime_congruences hab s hs (v r)
  have hcast : ‖(N r : ℂ) - L‖ = |(N r : ℝ) - ((b : ℝ) - a) * ∏ p ∈ s, (p : ℝ)⁻¹| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hcast]
  exact mul_le_of_le_one_left (norm_nonneg _) hcrt

private def degreeProduct {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R) (k : ℕ) : R :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i

@[simp] private theorem degreeProduct_zero {ι R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R) : degreeProduct s f 0 = 1 := by
  simp [degreeProduct]

private theorem degreeProduct_succ_insert {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (f : ι → R) (k : ℕ) :
    degreeProduct (insert a s) f (k + 1) = degreeProduct s f (k + 1) + f a * degreeProduct s f k := by
  have hn {t : Finset ι} {j : ℕ} (ht : t ∈ s.powersetCard j) : a ∉ t :=
    fun h => ha ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr fun t ht him => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp him
    exact hn ht (mem_insert_self _ _)
  rw [degreeProduct, powersetCard_succ_insert ha, sum_union hd]
  congr 1
  rw [sum_image, degreeProduct, mul_sum]
  · exact sum_congr rfl fun t ht => prod_insert (hn ht)
  · intro u hu v hv huv
    simpa [erase_insert (hn hu), erase_insert (hn hv)] using congrArg (fun t => t.erase a) huv

/-- The contribution of monomials of degrees below `r` in `∏ (1 + f i)`. -/
def truncatedProduct {ι : Type*} (s : Finset ι) (f : ι → ℂ) (r : ℕ) : ℂ :=
  ∑ k ∈ range r, ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i

private theorem truncatedProduct_succ_insert {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (f : ι → ℂ) (r : ℕ) :
    truncatedProduct (insert a s) f (r + 1) =
      truncatedProduct s f (r + 1) + f a * truncatedProduct s f r := by
  change ∑ k ∈ range (r + 1), degreeProduct (insert a s) f k =
    (∑ k ∈ range (r + 1), degreeProduct s f k) + f a * ∑ k ∈ range r, degreeProduct s f k
  rw [sum_range_succ', sum_range_succ', degreeProduct_zero, degreeProduct_zero]
  simp_rw [degreeProduct_succ_insert ha, sum_add_distrib, ← mul_sum]
  ring

/-- If each full factor has norm at most one, the truncation error is bounded
by the sum of the absolute monomials of the first omitted degree. -/
theorem norm_prod_one_add_sub_truncatedProduct_le {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖1 + f i‖ ≤ 1) (r : ℕ) :
    ‖(∏ i ∈ s, (1 + f i)) - truncatedProduct s f r‖ ≤
      ∑ t ∈ s.powersetCard r, ∏ i ∈ t, ‖f i‖ := by
  classical
  change ‖(∏ i ∈ s, (1 + f i)) - truncatedProduct s f r‖ ≤ degreeProduct s (fun i => ‖f i‖) r
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [truncatedProduct]
    | succ r =>
      have hem (k : ℕ) : (∅ : Finset ι).powersetCard (k + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      rw [truncatedProduct, sum_range_succ']
      simp [degreeProduct, hem]
  | @insert a s ha ih =>
    cases r with
    | zero =>
      simp only [truncatedProduct, range_zero, sum_empty, sub_zero, degreeProduct_zero, norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) hf
    | succ r =>
      have hs (i : ι) (hi : i ∈ s) : ‖1 + f i‖ ≤ 1 := hf i (mem_insert_of_mem hi)
      rw [truncatedProduct_succ_insert ha, degreeProduct_succ_insert ha, prod_insert ha]
      let P := ∏ i ∈ s, (1 + f i)
      have hdiff : (1 + f a) * P - (truncatedProduct s f (r + 1) + f a * truncatedProduct s f r) =
          (P - truncatedProduct s f (r + 1)) + f a * (P - truncatedProduct s f r) := by ring
      rw [hdiff]
      exact (norm_add_le _ _).trans (by
        rw [norm_mul]
        exact add_le_add (ih hs (r + 1)) (mul_le_mul_of_nonneg_left (ih hs r) (norm_nonneg _)))

/-- The perturbation of a prime's local phase, supported on specified residue classes. -/
def primeResidueWeight (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (n p : ℕ) : ℂ :=
  ∑ v ∈ T p, if n ≡ v [MOD p] then w p v else 0

/-- The expected perturbation under a uniform residue at that prime. -/
noncomputable def primeResidueMean (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (p : ℕ) : ℂ :=
  (∑ v ∈ T p, w p v) / (p : ℂ)

private theorem norm_primeResidueMean_le (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (p : ℕ) :
    ‖primeResidueMean T w p‖ ≤ (∑ v ∈ T p, ‖w p v‖) / (p : ℝ) := by
  simpa [primeResidueMean, norm_div] using
    div_le_div_of_nonneg_right (norm_sum_le (T p) fun v => w p v) (Nat.cast_nonneg p : 0 ≤ (p : ℝ))

private theorem sum_prod_norm_primeResidueWeight_le {a b : ℕ} (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ n ∈ Ico a b, ∏ p ∈ s, ‖primeResidueWeight T w n p‖) ≤
      ((b : ℝ) - a) * (∏ p ∈ s, (∑ v ∈ T p, ‖w p v‖) / p) + ∏ p ∈ s, ∑ v ∈ T p, ‖w p v‖ := by
  let g (n p : ℕ) : ℝ := ∑ v ∈ T p, if n ≡ v [MOD p] then ‖w p v‖ else 0
  have hg (n p : ℕ) : ‖primeResidueWeight T w n p‖ ≤ g n p := by
    unfold primeResidueWeight g
    refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
    split_ifs <;> simp
  have hcrt := norm_sum_weighted_prime_congruences_sub hab s hs T (fun p v => (‖w p v‖ : ℂ))
  have hcast (n p : ℕ) : primeResidueWeight T (fun p v => (‖w p v‖ : ℂ)) n p = (g n p : ℂ) := by
    simp only [primeResidueWeight, g, Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  change ‖(∑ n ∈ Ico a b, ∏ p ∈ s, primeResidueWeight T (fun p v => (‖w p v‖ : ℂ)) n p) - _‖ ≤ _
    at hcrt
  simp_rw [hcast] at hcrt
  have hreal : |(∑ n ∈ Ico a b, ∏ p ∈ s, g n p) -
      ((b : ℝ) - a) * (∏ p ∈ s, (∑ v ∈ T p, ‖w p v‖) / p)| ≤ ∏ p ∈ s, ∑ v ∈ T p, ‖w p v‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hcrt
  calc
    _ ≤ ∑ n ∈ Ico a b, ∏ p ∈ s, g n p :=
      sum_le_sum fun n _ => prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hg n p)
    _ ≤ _ := by linarith [(le_abs_self _).trans hreal]

/-- Compare the mean of a product of bounded local phases to the product of
the uniform residue means, keeping CRT comparisons only through degree `r`. -/
theorem norm_sum_primeResiduePhases_sub {a b : ℕ} (hab : a ≤ b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (r : ℕ)
    (hlocal : ∀ n ∈ Ico a b, ∀ p ∈ s, ‖1 + primeResidueWeight T w n p‖ ≤ 1)
    (hmean : ∀ p ∈ s, ‖1 + primeResidueMean T w p‖ ≤ 1) :
    ‖(∑ n ∈ Ico a b, ∏ p ∈ s, (1 + primeResidueWeight T w n p)) -
      ((b : ℂ) - a) * (∏ p ∈ s, (1 + primeResidueMean T w p))‖ ≤
      (∑ k ∈ range (r + 1), ∑ t ∈ s.powersetCard k, ∏ p ∈ t, ∑ v ∈ T p, ‖w p v‖) +
        2 * ((b : ℝ) - a) * (∑ t ∈ s.powersetCard r, ∏ p ∈ t, (∑ v ∈ T p, ‖w p v‖) / p) := by
  let L : ℝ := (b : ℝ) - a
  have hL : 0 ≤ L := sub_nonneg.mpr (by exact_mod_cast hab)
  let P := ∑ n ∈ Ico a b, ∏ p ∈ s, (1 + primeResidueWeight T w n p)
  let P' := ∑ n ∈ Ico a b, truncatedProduct s (primeResidueWeight T w n) r
  let Q := (L : ℂ) * (∏ p ∈ s, (1 + primeResidueMean T w p))
  let Q' := (L : ℂ) * truncatedProduct s (primeResidueMean T w) r
  let A : ℕ → ℝ := degreeProduct s (fun p => ∑ v ∈ T p, ‖w p v‖)
  let B := degreeProduct s (fun p => (∑ v ∈ T p, ‖w p v‖) / (p : ℝ)) r
  have hp : ‖P - P'‖ ≤ L * B + A r := by
    dsimp only [P, P']
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n hn =>
      norm_prod_one_add_sub_truncatedProduct_le s _ (hlocal n hn) r).trans ?_)
    rw [sum_comm]
    simp only [A, B, degreeProduct, L, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    exact sum_prod_norm_primeResidueWeight_le hab t
      (fun p hp => hs p ((mem_powersetCard.mp ht).1 hp)) T w
  have hq : ‖Q - Q'‖ ≤ L * B := by
    dsimp only [Q, Q']
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL]
    refine mul_le_mul_of_nonneg_left ((norm_prod_one_add_sub_truncatedProduct_le s _ hmean r).trans ?_) hL
    exact sum_le_sum fun t _ =>
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => norm_primeResidueMean_le T w p)
  have hpq : ‖P' - Q'‖ ≤ ∑ k ∈ range r, A k := by
    dsimp only [P', Q', truncatedProduct]
    simp only [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    have hc : (L : ℂ) = (b : ℂ) - a := by dsimp [L]; push_cast; rfl
    rw [hc]
    exact norm_sum_weighted_prime_congruences_sub hab t
      (fun p hp => hs p ((mem_powersetCard.mp ht).1 hp)) T w
  have hc : (L : ℂ) = (b : ℂ) - a := by dsimp [L]; push_cast; rfl
  change ‖P - ((b : ℂ) - a) * (∏ p ∈ s, (1 + primeResidueMean T w p))‖ ≤ _
  rw [← hc]
  change ‖P - Q‖ ≤ _
  rw [show P - Q = (P - P' + (P' - Q')) + -(Q - Q') by ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_of_eq (norm_neg _))).trans ?_)
  rw [sum_range_succ]
  change ‖P - P'‖ + ‖P' - Q'‖ + ‖Q - Q'‖ ≤ (∑ k ∈ range r, A k) + A r + 2 * L * B
  linarith

/-- Uniform error after dividing by the number of sampled starts. -/
noncomputable def primeResidueError (s : Finset ℕ) (r L : ℕ) (K : ℝ) : ℝ :=
  (r + 1 : ℝ) * (max 1 s.card : ℕ) ^ r / L +
    2 * K ^ r * ∏ p ∈ s, (1 + (p : ℝ)⁻¹)

private theorem norm_expect_primeResiduePhases_sub {a b : ℕ} (hab : a < b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ)
    (r : ℕ) {K : ℝ} (hK : K ≤ 1) (hK₀ : 0 ≤ K)
    (hmass : ∀ p ∈ s, ∑ v ∈ T p, ‖w p v‖ ≤ K)
    (hlocal : ∀ n ∈ Ico a b, ∀ p ∈ s, ‖1 + primeResidueWeight T w n p‖ ≤ 1)
    (hmean : ∀ p ∈ s, ‖1 + primeResidueMean T w p‖ ≤ 1) :
    ‖(𝔼 n ∈ Ico a b, ∏ p ∈ s, (1 + primeResidueWeight T w n p)) -
      (∏ p ∈ s, (1 + primeResidueMean T w p))‖ ≤ primeResidueError s r (b - a) K := by
  have hL : 0 < b - a := Nat.sub_pos_of_lt hab
  have hL' : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast hL
  have hLℂ : ((b - a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hY : (1 : ℝ) ≤ (max 1 s.card : ℕ) := by exact_mod_cast (le_max_left 1 s.card)
  have hlower : (s.card : ℝ) ≤ (max 1 s.card : ℕ) := by exact_mod_cast (le_max_right 1 s.card)
  have hA : ∀ k ∈ range (r + 1),
      (∑ t ∈ s.powersetCard k, ∏ p ∈ t, ∑ v ∈ T p, ‖w p v‖) ≤ (max 1 s.card : ℕ) ^ r := by
    intro k hk
    calc
      _ ≤ ∑ _t ∈ s.powersetCard k, (1 : ℝ) := sum_le_sum fun t ht =>
        prod_le_one₀ (fun p _ => sum_nonneg fun _ _ => norm_nonneg _) fun p hp =>
          (hmass p ((mem_powersetCard.mp ht).1 hp)).trans hK
      _ = (s.card.choose k : ℝ) := by simp [card_powersetCard]
      _ ≤ (s.card : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow s.card k
      _ ≤ (max 1 s.card : ℕ) ^ r := by
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlower _).trans
          (pow_le_pow_right₀ hY (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  have hB : (∑ t ∈ s.powersetCard r, ∏ p ∈ t, (∑ v ∈ T p, ‖w p v‖) / (p : ℝ)) ≤
      K ^ r * ∏ p ∈ s, (1 + (p : ℝ)⁻¹) := by
    calc
      _ ≤ ∑ t ∈ s.powersetCard r, ∏ p ∈ t, K * (p : ℝ)⁻¹ := by
        refine sum_le_sum fun t ht => prod_le_prod₀ (fun p _ =>
          div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg p)) fun p hp => ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hmass p ((mem_powersetCard.mp ht).1 hp)) (by positivity)
      _ = K ^ r * ∑ t ∈ s.powersetCard r, ∏ p ∈ t, (p : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]
      _ ≤ _ := by
        rw [prod_one_add]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_powerset.mpr (mem_powersetCard.mp ht).1)
          (fun _ _ _ => by positivity)) (pow_nonneg hK₀ _)
  have h := norm_sum_primeResiduePhases_sub hab.le s hs T w r hlocal hmean
  rw [← Nat.cast_sub hab.le, ← Nat.cast_sub hab.le] at h
  rw [expect_eq_sum_div_card, Nat.card_Ico, div_sub' hLℂ, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hL').mpr
  have hAsum := sum_le_sum hA
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hAsum
  have hBmul := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * ((b - a : ℕ) : ℝ) by positivity)
  refine h.trans ((add_le_add hAsum hBmul).trans_eq ?_)
  unfold primeResidueError
  field_simp [hL'.ne']

private theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' (j : ι) (hj : j ∈ s) : ‖f j‖ ≤ 1 := hf j (mem_insert_of_mem hj)
    have hg' (j : ι) (hj : j ∈ s) : ‖g j‖ ≤ 1 := hg j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    have hF : ‖F‖ ≤ 1 := by
      dsimp only [F]
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) hf'
    change ‖f i * F - g i * G‖ ≤ _
    rw [show f i * F - g i * G = (f i - g i) * F + g i * (F - G) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hF)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg i (mem_insert_self _ _))).trans (ih hf' hg'))

private theorem expect_abs_residue_covariance_le {p H : ℕ} (hp : 0 < p) (hH : 0 < H)
    (d j : ℕ) :
    (𝔼 k ∈ Ico d (d + H), |(if k ≡ j [MOD p] then 1 / (p : ℝ) else 0) - 1 / (p : ℝ) ^ 2|) ≤
      2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H) := by
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hJ : (Ico d (d + H)).Nonempty := ⟨d, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let F (k : ℕ) : ℝ := if k ≡ j [MOD p] then 1 / (p : ℝ) else 0
  have hF (k : ℕ) : 0 ≤ F k := by dsimp [F]; split_ifs <;> positivity
  change (𝔼 k ∈ Ico d (d + H), |F k - 1 / (p : ℝ) ^ 2|) ≤ _
  refine (expect_le_expect (fun k _ => (abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (hF k), abs_of_nonneg (by positivity : 0 ≤ 1 / (p : ℝ) ^ 2)]))).trans ?_
  rw [expect_add_distrib, expect_const hJ, expect_eq_sum_div_card, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hcount := (le_abs_self _).trans (card_congruence_interval (a := d) (b := d + H) (by omega) hp j)
  push_cast at hcount
  rw [show (d : ℝ) + H - d = H by ring] at hcount
  have hcount' : (((Ico d (d + H)).filter fun k => k ≡ j [MOD p]).card : ℝ) ≤ H / (p : ℝ) + 1 := by
    linarith
  dsimp only [F]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcount' (show 0 ≤ 1 / (p : ℝ) by positivity)) hHr.le) le_rfl).trans_eq ?_
  field_simp [hpr.ne', hHr.ne']
  ring

private theorem conj_finite_expect {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    conj (𝔼 i ∈ s, f i) = 𝔼 i ∈ s, conj (f i) := by
  simp only [Finset.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

/-- Marginal and pair comparison bounds control the finite second moment
of the short mean around the common model mean. -/
theorem expect_norm_shortMean_sub_sq_le {ι κ : Type*}
    (T : Finset ι) (J : Finset κ) (hT : T.Nonempty) (hJ : J.Nonempty)
    (f : ι → κ → ℂ) (μ : ℂ) (modelPair : κ → κ → ℂ)
    (E_m E_p : ℝ) (hμ : ‖μ‖ ≤ 1)
    (hMarginal : ∀ j ∈ J, ‖(𝔼 t ∈ T, f t j) - μ‖ ≤ E_m)
    (hPair : ∀ j ∈ J, ∀ k ∈ J,
      ‖(𝔼 t ∈ T, f t j * conj (f t k)) - modelPair j k‖ ≤ E_p) :
    (𝔼 t ∈ T, ‖(𝔼 j ∈ J, f t j) - μ‖ ^ 2) ≤
      2 * E_m + E_p + (𝔼 j ∈ J, 𝔼 k ∈ J, ‖modelPair j k - μ * conj μ‖) := by
  let x (t : ι) (j : κ) : ℂ := f t j - μ
  let m (j : κ) : ℂ := 𝔼 t ∈ T, f t j
  let c (j k : κ) : ℂ := 𝔼 t ∈ T, f t j * conj (f t k)
  let B : ℝ := 2 * E_m + E_p
  have hcenter (t : ι) : (𝔼 j ∈ J, x t j) = (𝔼 j ∈ J, f t j) - μ := by
    simp only [x, Finset.expect_sub_distrib, Finset.expect_const hJ]
  have hmoment : (𝔼 t ∈ T, ‖(𝔼 j ∈ J, f t j) - μ‖ ^ 2) =
      𝔼 j ∈ J, 𝔼 k ∈ J, 𝔼 t ∈ T, (x t j * conj (x t k)).re := by
    simp_rw [← hcenter]
    calc
      _ = 𝔼 t ∈ T, ((𝔼 j ∈ J, x t j) * conj (𝔼 j ∈ J, x t j)).re := by
        simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      _ = 𝔼 t ∈ T, 𝔼 j ∈ J, 𝔼 k ∈ J, (x t j * conj (x t k)).re := by
        simp only [conj_finite_expect, Finset.expect_mul_expect, Complex.re_expect]
      _ = _ := by
        rw [Finset.expect_comm T J]
        apply Finset.expect_congr rfl
        intro j _
        exact Finset.expect_comm T J (fun t k => (x t j * conj (x t k)).re)
  have hexpand (j k : κ) :
      (𝔼 t ∈ T, x t j * conj (x t k)) =
        (c j k - modelPair j k) + (modelPair j k - μ * conj μ) -
          (m j - μ) * conj μ - μ * conj (m k - μ) := by
    calc
      _ = (𝔼 t ∈ T, (f t j * conj (f t k) - f t j * conj μ -
          μ * conj (f t k) + μ * conj μ)) := by
        apply Finset.expect_congr rfl
        intro t _
        dsimp only [x]
        rw [map_sub]
        ring
      _ = c j k - m j * conj μ - μ * conj (m k) + μ * conj μ := by
        rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib]
        dsimp only [c, m]
        rw [← Finset.expect_mul T (fun t => f t j) (conj μ),
          ← Finset.mul_expect T (fun t => conj (f t k)) μ,
          ← conj_finite_expect, Finset.expect_const hT]
      _ = _ := by rw [map_sub]; ring
  have hlocal (j : κ) (hj : j ∈ J) (k : κ) (hk : k ∈ J) :
      (𝔼 t ∈ T, (x t j * conj (x t k)).re) ≤
        B + ‖modelPair j k - μ * conj μ‖ := by
    have hleft : ‖(m j - μ) * conj μ‖ ≤ E_m := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hμ).trans (hMarginal j hj)
    have hright : ‖μ * conj (m k - μ)‖ ≤ E_m := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ).trans (hMarginal k hk)
    rw [← Complex.re_expect, hexpand]
    refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have hfirst := norm_add_le (c j k - modelPair j k) (modelPair j k - μ * conj μ)
    have hsecond := norm_sub_le
      (c j k - modelPair j k + (modelPair j k - μ * conj μ)) ((m j - μ) * conj μ)
    have hp : ‖c j k - modelPair j k‖ ≤ E_p := hPair j hj k hk
    dsimp only [B]
    linarith
  rw [hmoment]
  calc
    _ ≤ (𝔼 j ∈ J, 𝔼 k ∈ J, (B + ‖modelPair j k - μ * conj μ‖)) :=
      Finset.expect_le_expect (fun j hj => Finset.expect_le_expect (hlocal j hj))
    _ = _ := by simp only [Finset.expect_add_distrib, Finset.expect_const hJ, B]

private def shiftPrimeResidue (p j : ℕ) : ℕ := (-(j : ZMod p)).val

private theorem modEq_shiftPrimeResidue_iff {p : ℕ} (hp : p ≠ 0) (n j : ℕ) :
    n ≡ shiftPrimeResidue p j [MOD p] ↔ p ∣ n + j := by
  let : NeZero p := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_zero_iff]
  unfold shiftPrimeResidue
  rw [ZMod.natCast_zmod_val, Nat.cast_add, eq_neg_iff_add_eq_zero]

private theorem shiftPrimeResidue_eq_iff {p : ℕ} (hp : p ≠ 0) (j k : ℕ) :
    shiftPrimeResidue p j = shiftPrimeResidue p k ↔ j ≡ k [MOD p] := by
  let : NeZero p := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have hc := congrArg (fun v : ℕ => (v : ZMod p)) h
    simpa only [shiftPrimeResidue, ZMod.natCast_zmod_val, neg_inj] using hc
  · intro h
    simp only [shiftPrimeResidue, h]

private theorem shiftPrimeResidue_modEq_iff {p : ℕ} (hp : p ≠ 0) (j k : ℕ) :
    shiftPrimeResidue p j ≡ shiftPrimeResidue p k [MOD p] ↔
      shiftPrimeResidue p j = shiftPrimeResidue p k := by
  let : NeZero p := ⟨hp⟩
  change shiftPrimeResidue p j % p = shiftPrimeResidue p k % p ↔ _
  unfold shiftPrimeResidue
  rw [Nat.mod_eq_of_lt (ZMod.val_lt (-(j : ZMod p))),
    Nat.mod_eq_of_lt (ZMod.val_lt (-(k : ZMod p)))]

private def singlePhaseResidues (j p : ℕ) : Finset ℕ := {shiftPrimeResidue p j}

private def singlePhaseWeights (z : ℂ) (_p _v : ℕ) : ℂ := z - 1

private def pairPhaseResidues (j k p : ℕ) : Finset ℕ :=
  if shiftPrimeResidue p j = shiftPrimeResidue p k then ∅
  else {shiftPrimeResidue p j, shiftPrimeResidue p k}

private def pairPhaseWeights (z : ℂ) (j p v : ℕ) : ℂ :=
  if v = shiftPrimeResidue p j then z - 1 else conj z - 1

private theorem one_add_primeResidueWeight_single (z : ℂ) {p : ℕ} (hp : p ≠ 0) (j n : ℕ) :
    1 + primeResidueWeight (singlePhaseResidues j) (singlePhaseWeights z) n p =
      if p ∣ n + j then z else 1 := by
  simp only [primeResidueWeight, singlePhaseResidues, singlePhaseWeights, sum_singleton,
    modEq_shiftPrimeResidue_iff hp]
  split_ifs <;> ring

private theorem one_add_primeResidueMean_single (z : ℂ) (j p : ℕ) :
    1 + primeResidueMean (singlePhaseResidues j) (singlePhaseWeights z) p =
      1 + (z - 1) / (p : ℂ) := by
  simp [primeResidueMean, singlePhaseResidues, singlePhaseWeights]

private theorem sum_norm_singlePhaseWeights (z : ℂ) (j p : ℕ) :
    (∑ v ∈ singlePhaseResidues j p, ‖singlePhaseWeights z p v‖) = ‖z - 1‖ := by
  simp [singlePhaseResidues, singlePhaseWeights]

private theorem one_add_primeResidueWeight_pair {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : p ≠ 0) (j k n : ℕ) :
    1 + primeResidueWeight (pairPhaseResidues j k) (pairPhaseWeights z j) n p =
      (if p ∣ n + j then z else 1) * (if p ∣ n + k then conj z else 1) := by
  have hu : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  simp only [← modEq_shiftPrimeResidue_iff hp]
  by_cases h : shiftPrimeResidue p j = shiftPrimeResidue p k
  · simp [primeResidueWeight, pairPhaseResidues, h, hu]
    split_ifs <;> simp
  · have h' : shiftPrimeResidue p k ≠ shiftPrimeResidue p j := Ne.symm h
    have hn : shiftPrimeResidue p j ∉ ({shiftPrimeResidue p k} : Finset ℕ) := by simpa using h
    simp only [primeResidueWeight, pairPhaseResidues, ite_eq_right h, sum_insert hn, sum_singleton,
      pairPhaseWeights, ite_true, ite_eq_right h']
    by_cases hj : n ≡ shiftPrimeResidue p j [MOD p]
    · have hk : ¬ n ≡ shiftPrimeResidue p k [MOD p] := fun hk =>
        h ((shiftPrimeResidue_modEq_iff hp j k).mp (hj.symm.trans hk))
      simp [hj, hk]
    · by_cases hk : n ≡ shiftPrimeResidue p k [MOD p]
      · simp [hj, hk]
      · simp [hj, hk]

private theorem norm_one_add_primeResidueWeight_single {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : p ≠ 0) (j n : ℕ) :
    ‖1 + primeResidueWeight (singlePhaseResidues j) (singlePhaseWeights z) n p‖ = 1 := by
  rw [one_add_primeResidueWeight_single z hp]
  split_ifs <;> simp [hz]

private theorem norm_one_add_primeResidueWeight_pair {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : p ≠ 0) (j k n : ℕ) :
    ‖1 + primeResidueWeight (pairPhaseResidues j k) (pairPhaseWeights z j) n p‖ = 1 := by
  rw [one_add_primeResidueWeight_pair hz hp]
  split_ifs <;> simp [hz]

private theorem sum_norm_pairPhaseWeights_le (z : ℂ) (j k p : ℕ) :
    (∑ v ∈ pairPhaseResidues j k p, ‖pairPhaseWeights z j p v‖) ≤ 2 * ‖z - 1‖ := by
  by_cases h : shiftPrimeResidue p j = shiftPrimeResidue p k
  · simp only [pairPhaseResidues, ite_eq_left h, sum_empty]
    positivity
  · have h' : shiftPrimeResidue p k ≠ shiftPrimeResidue p j := Ne.symm h
    have hn : shiftPrimeResidue p j ∉ ({shiftPrimeResidue p k} : Finset ℕ) := by simpa using h
    have hc : ‖conj z - 1‖ = ‖z - 1‖ := by
      simpa only [map_sub, map_one] using (Complex.norm_conj (z - 1))
    simp only [pairPhaseResidues, ite_eq_right h, sum_insert hn, sum_singleton, pairPhaseWeights,
      ite_true, ite_eq_right h', hc, two_mul, le_refl]

private theorem one_add_primeResidueMean_pair (z : ℂ) (j k p : ℕ) :
    1 + primeResidueMean (pairPhaseResidues j k) (pairPhaseWeights z j) p =
      if shiftPrimeResidue p j = shiftPrimeResidue p k then 1
      else 1 + ((z - 1) + (conj z - 1)) / (p : ℂ) := by
  by_cases h : shiftPrimeResidue p j = shiftPrimeResidue p k
  · simp [primeResidueMean, pairPhaseResidues, h]
  · have h' : shiftPrimeResidue p k ≠ shiftPrimeResidue p j := Ne.symm h
    have hn : shiftPrimeResidue p j ∉ ({shiftPrimeResidue p k} : Finset ℕ) := by simpa using h
    simp only [primeResidueMean, pairPhaseResidues, ite_eq_right h, sum_insert hn, sum_singleton,
      pairPhaseWeights, ite_true, ite_eq_right h']

private theorem norm_one_add_primeResidueMean_single_le {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ‖1 + primeResidueMean (singlePhaseResidues j) (singlePhaseWeights z) p‖ ≤ 1 := by
  rw [one_add_primeResidueMean_single]
  let t : ℝ := (p : ℝ)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 ≤ 1 - t := by
    apply sub_nonneg.mpr
    change (p : ℝ)⁻¹ ≤ 1
    have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simpa only [one_div, inv_one] using (one_div_le_one_div_of_le zero_lt_one hp₁)
  have he : 1 + (z - 1) / (p : ℂ) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * z := by
    dsimp [t]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  calc
    _ ≤ (1 - t) + t := by
      simpa only [Complex.norm_of_nonneg ht', norm_mul, Complex.norm_of_nonneg ht, hz, mul_one]
        using (norm_add_le (((1 - t : ℝ) : ℂ)) ((t : ℂ) * z))
    _ = 1 := sub_add_cancel _ _

private theorem norm_one_add_primeResidueMean_pair_le {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : 2 ≤ p) (j k : ℕ) :
    ‖1 + primeResidueMean (pairPhaseResidues j k) (pairPhaseWeights z j) p‖ ≤ 1 := by
  rw [one_add_primeResidueMean_pair]
  split_ifs
  · simp
  let t : ℝ := (p : ℝ)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 ≤ 1 - 2*t := by
    apply sub_nonneg.mpr
    change 2*(p : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    have hp₁ : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact (div_le_one (zero_lt_two.trans_le hp₁)).mpr hp₁
  have he : 1 + ((z - 1) + (conj z - 1)) / (p : ℂ) =
      ((1 - 2*t : ℝ) : ℂ) + (t : ℂ) * z + (t : ℂ) * conj z := by
    dsimp [t]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  calc
    _ ≤ (1 - 2*t) + t + t := by
      have hm : ‖((1 - 2*t : ℝ) : ℂ) + (t : ℂ) * z + (t : ℂ) * conj z‖ ≤
          ‖((1 - 2*t : ℝ) : ℂ)‖ + ‖(t : ℂ) * z‖ + ‖(t : ℂ) * conj z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      simpa only [norm_mul, Complex.norm_of_nonneg ht', Complex.norm_of_nonneg ht,
        Complex.norm_conj, hz, mul_one] using hm
    _ = 1 := by ring

private theorem one_add_primeResidueMean_pair_sub {z : ℂ} (hz : ‖z‖ = 1)
    {p : ℕ} (hp : p ≠ 0) (j k : ℕ) :
    (1 + primeResidueMean (pairPhaseResidues j k) (pairPhaseWeights z j) p) -
      (1 + (z - 1) / (p : ℂ)) * (1 + (conj z - 1) / (p : ℂ)) =
        ((z - 1) * (conj z - 1)) *
          ((if j ≡ k [MOD p] then (p : ℂ)⁻¹ else 0) - ((p : ℂ)⁻¹) ^ 2) := by
  have hu : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  have hzero : (z - 1) + (conj z - 1) + (z - 1) * (conj z - 1) = 0 := by
    calc
      _ = z * conj z - 1 := by ring
      _ = 0 := by rw [hu, sub_self]
  have hmodel : 1 + primeResidueMean (pairPhaseResidues j k) (pairPhaseWeights z j) p =
      1 + ((z - 1) + (conj z - 1) +
        (if j ≡ k [MOD p] then (z - 1) * (conj z - 1) else 0)) / (p : ℂ) := by
    simp only [one_add_primeResidueMean_pair, shiftPrimeResidue_eq_iff hp]
    split_ifs <;> simp [hzero]
  rw [hmodel]
  split_ifs <;> simp only [div_eq_mul_inv] <;> ring

/-- The phase `z` to the power of the number of prime divisors in `s`. -/
def truncatedPrimePhase (s : Finset ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ s, if p ∣ n then z else 1

theorem truncatedPrimePhase_eq_pow (s : Finset ℕ) (z : ℂ) (n : ℕ) :
    truncatedPrimePhase s z n = z ^ (s.filter (· ∣ n)).card := by
  simp [truncatedPrimePhase, prod_ite, prod_const]

/-- The independent uniform-residue mean for the truncated phase. -/
noncomputable def truncatedPrimeMean (s : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ s, (1 + (z - 1) / (p : ℂ))

private noncomputable def truncatedPrimePairMean (s : Finset ℕ) (z : ℂ) (j k : ℕ) : ℂ :=
  ∏ p ∈ s, (1 + primeResidueMean (pairPhaseResidues j k) (pairPhaseWeights z j) p)

private theorem norm_truncatedPrimeMean_le {z : ℂ} (hz : ‖z‖ = 1)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : ‖truncatedPrimeMean s z‖ ≤ 1 := by
  rw [truncatedPrimeMean, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  rw [← one_add_primeResidueMean_single z 0 p]
  exact norm_one_add_primeResidueMean_single_le hz (hs p hp).pos 0

private theorem expect_truncatedPrimeCovariance_le {z : ℂ} (hz : ‖z‖ = 1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {H : ℕ} (hH : 0 < H) (d : ℕ) :
    (𝔼 j ∈ Ico d (d + H), 𝔼 k ∈ Ico d (d + H),
      ‖truncatedPrimePairMean s z j k - truncatedPrimeMean s z * conj (truncatedPrimeMean s z)‖) ≤
    ‖z - 1‖ ^ 2 * ∑ p ∈ s, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H)) := by
  let J := Ico d (d + H)
  let g (p j k : ℕ) : ℝ := |(if k ≡ j [MOD p] then 1 / (p : ℝ) else 0) - 1 / (p : ℝ) ^ 2|
  have hJ : J.Nonempty := ⟨d, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hconj (p : ℕ) : conj (1 + (z - 1) / (p : ℂ)) = 1 + (conj z - 1) / (p : ℂ) := by
    simp only [map_add, map_one, map_div₀, map_sub, map_natCast]
  have hpt (j k : ℕ) :
      ‖truncatedPrimePairMean s z j k - truncatedPrimeMean s z * conj (truncatedPrimeMean s z)‖ ≤
        ‖z - 1‖ ^ 2 * ∑ p ∈ s, g p j k := by
    rw [truncatedPrimePairMean, truncatedPrimeMean, map_prod, ← prod_mul_distrib]
    simp only [hconj]
    refine (norm_prod_sub_prod_le_sum s _ _ (fun p hp =>
      norm_one_add_primeResidueMean_pair_le hz (hs p hp).two_le j k) ?_).trans ?_
    · intro p hp
      rw [← hconj, norm_mul, Complex.norm_conj, ← one_add_primeResidueMean_single z 0 p]
      have h := norm_one_add_primeResidueMean_single_le hz (hs p hp).pos 0
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans h
    · rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hnorm : ‖conj z - 1‖ = ‖z - 1‖ := by
        simpa only [map_sub, map_one] using Complex.norm_conj (z - 1)
      rw [one_add_primeResidueMean_pair_sub hz (hs p hp).ne_zero j k, norm_mul, norm_mul, hnorm, ← sq]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hcast : (if j ≡ k [MOD p] then (p : ℂ)⁻¹ else 0) - ((p : ℂ)⁻¹) ^ 2 =
          (((if k ≡ j [MOD p] then 1 / (p : ℝ) else 0) - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by
        simp only [show k ≡ j [MOD p] ↔ j ≡ k [MOD p] from ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩]
        split_ifs <;> push_cast <;> simp [one_div, inv_pow]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 𝔼 j ∈ J, 𝔼 k ∈ J, ‖z - 1‖ ^ 2 * ∑ p ∈ s, g p j k :=
      expect_le_expect fun j _ => expect_le_expect fun k _ => hpt j k
    _ = ‖z - 1‖ ^ 2 * ∑ p ∈ s, 𝔼 j ∈ J, 𝔼 k ∈ J, g p j k := by
      simp only [← mul_expect, expect_sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => expect_le hJ fun j _ => ?_
      exact expect_abs_residue_covariance_le (hs p hp).pos hH d j

/-- The low-frequency second moment for short averages of the truncated
prime phase over an interval of starts. The covariance estimate is averaged
over both offsets in the short interval. -/
theorem expect_truncatedPrimePhase_secondMoment_le {a b H : ℕ} (hab : a < b) (hH : 0 < H)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {z : ℂ} (hz : ‖z‖ = 1) (hsmall : 2 * ‖z - 1‖ ≤ 1)
    (r : ℕ) :
    (𝔼 n ∈ Ico a b, ‖(𝔼 j ∈ Ico 1 (H + 1), truncatedPrimePhase s z (n + j)) -
      truncatedPrimeMean s z‖ ^ 2) ≤
      3 * primeResidueError s r (b - a) (2 * ‖z - 1‖) +
        ‖z - 1‖ ^ 2 * ∑ p ∈ s, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H)) := by
  let T := Ico a b
  let J := Ico 1 (H + 1)
  let K := 2 * ‖z - 1‖
  let E := primeResidueError s r (b - a) K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT : T.Nonempty := ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hJ : J.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hsingle (j : ℕ) : ‖(𝔼 n ∈ T, truncatedPrimePhase s z (n + j)) - truncatedPrimeMean s z‖ ≤ E := by
    have h := norm_expect_primeResiduePhases_sub hab s hs (singlePhaseResidues j) (singlePhaseWeights z)
      r hsmall hK (fun p _ => by rw [sum_norm_singlePhaseWeights]; linarith [norm_nonneg (z - 1)])
      (fun n _ p hp => (norm_one_add_primeResidueWeight_single hz (hs p hp).ne_zero j n).le)
      (fun p hp => norm_one_add_primeResidueMean_single_le hz (hs p hp).pos j)
    have hphase (n : ℕ) : (∏ p ∈ s, (1 + primeResidueWeight (singlePhaseResidues j) (singlePhaseWeights z) n p)) =
        truncatedPrimePhase s z (n + j) :=
      prod_congr rfl fun p hp => one_add_primeResidueWeight_single z (hs p hp).ne_zero j n
    simpa only [hphase, one_add_primeResidueMean_single, truncatedPrimeMean, T, E, K] using h
  have hpair (j k : ℕ) :
      ‖(𝔼 n ∈ T, truncatedPrimePhase s z (n + j) * conj (truncatedPrimePhase s z (n + k))) -
        truncatedPrimePairMean s z j k‖ ≤ E := by
    have h := norm_expect_primeResiduePhases_sub hab s hs (pairPhaseResidues j k) (pairPhaseWeights z j)
      r hsmall hK (fun p _ => sum_norm_pairPhaseWeights_le z j k p)
      (fun n _ p hp => (norm_one_add_primeResidueWeight_pair hz (hs p hp).ne_zero j k n).le)
      (fun p hp => norm_one_add_primeResidueMean_pair_le hz (hs p hp).two_le j k)
    have hphase (n : ℕ) : (∏ p ∈ s, (1 + primeResidueWeight (pairPhaseResidues j k) (pairPhaseWeights z j) n p)) =
        truncatedPrimePhase s z (n + j) * conj (truncatedPrimePhase s z (n + k)) := by
      rw [truncatedPrimePhase, truncatedPrimePhase, map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      rw [one_add_primeResidueWeight_pair hz (hs p hp).ne_zero]
      split_ifs <;> simp_all
    simpa only [hphase, truncatedPrimePairMean, T, E, K] using h
  have h := expect_norm_shortMean_sub_sq_le T J hT hJ (fun n j => truncatedPrimePhase s z (n + j))
    (truncatedPrimeMean s z) (truncatedPrimePairMean s z) E E (norm_truncatedPrimeMean_le hz hs)
    (fun j _ => hsingle j) (fun j _ k _ => hpair j k)
  have hc := expect_truncatedPrimeCovariance_le hz s hs hH 1
  simp only [add_comm 1 H] at hc
  change _ ≤ 3 * E + _
  exact h.trans (by linarith)

/-- The phase of the full distinct prime-factor count. -/
noncomputable def omegaPhase (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((θ * (n.primeFactors.card : ℝ) : ℝ) : ℂ) * Complex.I)

theorem omegaPhase_eq_truncatedPrimePhase {n B : ℕ} (hn : 0 < n) (hnB : n ≤ B) (θ : ℝ) :
    omegaPhase θ n = truncatedPrimePhase (primesUpTo B) (Complex.exp ((θ : ℂ) * Complex.I)) n := by
  rw [truncatedPrimePhase_eq_pow]
  have hset : (primesUpTo B).filter (· ∣ n) = n.primeFactors := by
    ext p
    simp only [primesUpTo, mem_filter, mem_range, Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · intro h
      exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hn h.2).trans hnB), h.1⟩, h.2⟩
  rw [hset, ← Complex.exp_nat_mul]
  unfold omegaPhase
  congr 1
  push_cast
  ring

theorem norm_exp_phase_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  simpa only [mul_comm Complex.I (θ : ℂ), Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))

private theorem norm_truncatedPrimePhase_sub_le {s t : Finset ℕ} (hst : s ⊆ t)
    {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖truncatedPrimePhase t z n - truncatedPrimePhase s z n‖ ≤
      ∑ p ∈ t \ s, if p ∣ n then ‖z - 1‖ else 0 := by
  classical
  let f (p : ℕ) := if p ∣ n then z else 1
  let g (p : ℕ) := if p ∈ s then f p else 1
  have hg : (∏ p ∈ t, g p) = truncatedPrimePhase s z n := by
    dsimp only [g, truncatedPrimePhase, f]
    rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hst]
  rw [← hg]
  change ‖(∏ p ∈ t, f p) - ∏ p ∈ t, g p‖ ≤ _
  refine (norm_prod_sub_prod_le_sum t f g (fun p _ => ?_) (fun p _ => ?_)).trans ?_
  · dsimp only [f]; split_ifs <;> simp [hz]
  · dsimp only [g, f]; split_ifs <;> simp [hz]
  · rw [sdiff_eq_filter, sum_filter]
    apply sum_le_sum
    intro p _
    by_cases hp : p ∈ s <;> by_cases hn : p ∣ n <;> simp [f, g, hp, hn]

/-- Removing primes above a cutoff costs their reciprocal sum plus the
residue-counting discrepancy. The interval of starts may be shifted. -/
theorem expect_omegaPhase_tail_le {a b j Z B : ℕ} (hab : a < b) (ha : 0 < a + j)
    (hB : b + j ≤ B) (hZ : Z ≤ B) (θ : ℝ) :
    (𝔼 n ∈ Ico a b, ‖omegaPhase θ (n + j) -
      truncatedPrimePhase (primesUpTo Z) (Complex.exp ((θ : ℂ) * Complex.I)) (n + j)‖) ≤
      |θ| * ∑ p ∈ primesUpTo B \ primesUpTo Z, (1 / (p : ℝ) + 1 / ((b - a : ℕ) : ℝ)) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hst : primesUpTo Z ⊆ primesUpTo B := by
    simp only [primesUpTo, subset_iff, mem_filter, mem_range]
    exact fun _ h => ⟨h.1.trans_le (Nat.succ_le_succ hZ), h.2⟩
  have hL : 0 < ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  calc
    _ ≤ 𝔼 n ∈ Ico a b, ∑ p ∈ primesUpTo B \ primesUpTo Z,
        (if p ∣ n + j then ‖z - 1‖ else 0) := by
      refine expect_le_expect fun n hn => ?_
      have hn' := mem_Ico.mp hn
      rw [omegaPhase_eq_truncatedPrimePhase (B := B) (by omega) (by omega)]
      exact norm_truncatedPrimePhase_sub_le hst hz _
    _ = ∑ p ∈ primesUpTo B \ primesUpTo Z,
        𝔼 n ∈ Ico a b, (if p ∣ n + j then ‖z - 1‖ else 0) := expect_sum_comm _ _ _
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hprime : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
      simp only [← modEq_shiftPrimeResidue_iff hprime.ne_zero, expect_eq_sum_div_card, Nat.card_Ico]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcount := (le_abs_self _).trans
        (card_congruence_interval hab.le hprime.pos (shiftPrimeResidue p j))
      rw [← Nat.cast_sub hab.le] at hcount
      have hcount' : (((Ico a b).filter fun n => n ≡ shiftPrimeResidue p j [MOD p]).card : ℝ) ≤
          ((b - a : ℕ) : ℝ) / p + 1 := by linarith
      calc
        _ ≤ ((((b - a : ℕ) : ℝ) / p + 1) * ‖z - 1‖) / ((b - a : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcount' (norm_nonneg _)) hL.le
        _ = ‖z - 1‖ * (1 / (p : ℝ) + 1 / ((b - a : ℕ) : ℝ)) := by
          have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
          field_simp [hL.ne', hp'.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (norm_exp_phase_sub_one_le θ) (by positivity)

/-- An absolute first-moment bound for the full prime-factor phase. It
combines the truncated CRT second moment and the omitted-prime bound. -/
theorem expect_omegaPhase_shortMean_sub_le {a b H Z B : ℕ} (ha : 0 < a) (hab : a < b)
    (hH : 0 < H) (hB : b + H ≤ B) (hZ : Z ≤ B) (r : ℕ) {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    let s := primesUpTo Z
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    (𝔼 n ∈ Ico a b, ‖(𝔼 j ∈ Ico 1 (H + 1), omegaPhase θ (n + j)) - truncatedPrimeMean s z‖) ≤
      Real.sqrt (3 * primeResidueError s r (b - a) (2 * ‖z - 1‖) +
        ‖z - 1‖ ^ 2 * ∑ p ∈ s, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H))) +
      |θ| * ∑ p ∈ primesUpTo B \ s, (1 / (p : ℝ) + 1 / ((b - a : ℕ) : ℝ)) := by
  dsimp only
  let s := primesUpTo Z
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let J := Ico 1 (H + 1)
  let T := Ico a b
  let f (n j : ℕ) := omegaPhase θ (n + j)
  let g (n j : ℕ) := truncatedPrimePhase s z (n + j)
  let μ := truncatedPrimeMean s z
  let V := 3 * primeResidueError s r (b - a) (2 * ‖z - 1‖) +
    ‖z - 1‖ ^ 2 * ∑ p ∈ s, (2 / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * H))
  let D := |θ| * ∑ p ∈ primesUpTo B \ s, (1 / (p : ℝ) + 1 / ((b - a : ℕ) : ℝ))
  have hT : T.Nonempty := ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hJ : J.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsmall : 2 * ‖z - 1‖ ≤ 1 := by linarith [norm_exp_phase_sub_one_le θ]
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := (mem_filter.mp hp).2
  have hm : (𝔼 n ∈ T, ‖(𝔼 j ∈ J, g n j) - μ‖) ≤ Real.sqrt V := by
    apply Real.le_sqrt_of_sq_le
    have hc := expect_mul_sq_le_sq_mul_sq T (fun n => ‖(𝔼 j ∈ J, g n j) - μ‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, expect_const hT] at hc
    exact hc.trans (expect_truncatedPrimePhase_secondMoment_le hab hH s hprime hz hsmall r)
  have hdiff : (𝔼 n ∈ T, ‖(𝔼 j ∈ J, f n j) - (𝔼 j ∈ J, g n j)‖) ≤ D := by
    calc
      _ ≤ 𝔼 n ∈ T, 𝔼 j ∈ J, ‖f n j - g n j‖ := by
        apply expect_le_expect
        intro n _
        rw [← expect_sub_distrib]
        exact RCLike.norm_expect_le (K := ℂ)
      _ = 𝔼 j ∈ J, 𝔼 n ∈ T, ‖f n j - g n j‖ := expect_comm _ _ _
      _ ≤ D := by
        refine expect_le hJ fun j hj => ?_
        have hjH := (mem_Ico.mp hj).2
        exact expect_omegaPhase_tail_le hab (by omega) (by omega) hZ θ
  change (𝔼 n ∈ T, ‖(𝔼 j ∈ J, f n j) - μ‖) ≤ Real.sqrt V + D
  calc
    _ ≤ (𝔼 n ∈ T, (‖(𝔼 j ∈ J, f n j) - (𝔼 j ∈ J, g n j)‖ + ‖(𝔼 j ∈ J, g n j) - μ‖)) := by
      refine expect_le_expect fun n _ => ?_
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [expect_add_distrib]
      exact (add_le_add hdiff hm).trans_eq (add_comm _ _)

end Erdos122.Tau
