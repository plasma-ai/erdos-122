module

public import Erdos122.Tau.FourierMajorant
public import Erdos122.Tau.LowArc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FunProp

/-!
# Empirical short-window comparisons and the Fourier majorant
-/

@[expose] public section

namespace Erdos122.Tau

open Finset MeasureTheory
open scoped BigOperators

/-- The mean of the prime-factor phase at the next `H` integers. -/
noncomputable def shortOmegaPhaseMean (H u : ℕ) (θ : ℝ) : ℂ :=
  𝔼 j ∈ Ico 1 (H + 1), omegaPhase θ (u + j)

/-- The empirical phase mean on the whole block. -/
noncomputable def dyadicOmegaPhaseMean (Y : ℕ) (θ : ℝ) : ℂ :=
  𝔼 n ∈ Ico Y (2 * Y), omegaPhase θ n

/-- The total phase discrepancy averaged over the starts in the block. -/
noncomputable def omegaPhaseComparisonCost (δ : ℝ) (Y H : ℕ) : ℝ :=
  𝔼 u ∈ Ico Y (2 * Y), ∫ θ in -δ..δ,
    ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖

/-- The short empirical mean of the majorant for level `k`. -/
noncomputable def shortOmegaMajorantMean (δ : ℝ) (H u k : ℕ) : ℝ :=
  𝔼 j ∈ Ico 1 (H + 1), fourierMajorant δ ((u + j).primeFactors.card - (k : ℤ))

/-- The dyadic empirical mean of the majorant for level `k`. -/
noncomputable def dyadicOmegaMajorantMean (δ : ℝ) (Y k : ℕ) : ℝ :=
  𝔼 n ∈ Ico Y (2 * Y), fourierMajorant δ (n.primeFactors.card - (k : ℤ))

private theorem norm_omegaPhase (θ : ℝ) (n : ℕ) : ‖omegaPhase θ n‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem continuous_omegaPhase (n : ℕ) : Continuous (fun θ => omegaPhase θ n) := by
  unfold omegaPhase
  fun_prop

private theorem continuous_expect_phase {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Continuous (fun θ => 𝔼 j ∈ s, omegaPhase θ (f j)) := by
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum _ (fun j _ => continuous_omegaPhase (f j))).div_const _

private theorem continuous_phase_discrepancy (Y H u : ℕ) :
    Continuous (fun θ => ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖) :=
  ((continuous_expect_phase _ _).sub (continuous_expect_phase _ _)).norm

theorem omegaPhaseComparisonCost_eq_integral (δ : ℝ) (Y H : ℕ) :
    omegaPhaseComparisonCost δ Y H =
      ∫ θ in -δ..δ, 𝔼 u ∈ Ico Y (2 * Y),
        ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖ := by
  simp only [omegaPhaseComparisonCost, expect_eq_sum_div_card, div_eq_mul_inv,
    intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_finsetSum fun u _ =>
    (continuous_phase_discrepancy Y H u).intervalIntegrable _ _]

theorem omegaPhaseComparisonCost_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (Y H : ℕ) :
    0 ≤ omegaPhaseComparisonCost δ Y H := by
  exact expect_nonneg fun _ _ =>
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => norm_nonneg _

private noncomputable def majorantIntegrand (δ : ℝ) (k : ℕ) (θ : ℝ) : ℂ :=
  (fourierKernel δ θ : ℂ) * Complex.exp (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I)

private theorem continuous_majorantIntegrand (δ : ℝ) (k : ℕ) :
    Continuous (majorantIntegrand δ k) := by
  unfold majorantIntegrand fourierKernel
  fun_prop

private theorem expect_majorant_eq_integral {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ((𝔼 j ∈ s, fourierMajorant δ ((f j).primeFactors.card - (k : ℤ)) : ℝ) : ℂ) =
      ∫ θ in -δ..δ, majorantIntegrand δ k θ * (𝔼 j ∈ s, omegaPhase θ (f j)) := by
  simp only [expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]
  simp_rw [← mul_div_assoc, mul_sum, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum (s := s)
    (f := fun j θ => majorantIntegrand δ k θ * omegaPhase θ (f j)) (fun j _ =>
      ((continuous_majorantIntegrand δ k).mul (continuous_omegaPhase (f j))).intervalIntegrable _ _)]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [fourierMajorant_eq_integral hδ]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [majorantIntegrand, omegaPhase]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Fourier representation bounds the error uniformly in the level. -/
theorem shortOmegaMajorantMean_le_dyadic_add {δ : ℝ} (hδ : 0 < δ) (Y H u k : ℕ) :
    shortOmegaMajorantMean δ H u k ≤ dyadicOmegaMajorantMean δ Y k +
        (∫ θ in -δ..δ, ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖) / δ := by
  have horder : -δ ≤ δ := by linarith
  have h1 : Continuous (fun θ => majorantIntegrand δ k θ * shortOmegaPhaseMean H u θ) :=
    (continuous_majorantIntegrand δ k).mul (continuous_expect_phase _ _)
  have h2 : Continuous (fun θ => majorantIntegrand δ k θ * dyadicOmegaPhaseMean Y θ) :=
    (continuous_majorantIntegrand δ k).mul (continuous_expect_phase _ _)
  have heq :
      ((shortOmegaMajorantMean δ H u k - dyadicOmegaMajorantMean δ Y k : ℝ) : ℂ) =
        ∫ θ in -δ..δ, majorantIntegrand δ k θ *
          (shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ) := by
    rw [Complex.ofReal_sub, shortOmegaMajorantMean, expect_majorant_eq_integral _ _ hδ,
      dyadicOmegaMajorantMean, expect_majorant_eq_integral _ _ hδ]
    change ((∫ θ in -δ..δ, majorantIntegrand δ k θ * shortOmegaPhaseMean H u θ) -
      ∫ θ in -δ..δ, majorantIntegrand δ k θ * dyadicOmegaPhaseMean Y θ) = _
    rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    simp only [mul_sub]
  apply sub_le_iff_le_add'.mp
  calc
    _ ≤ ‖((shortOmegaMajorantMean δ H u k - dyadicOmegaMajorantMean δ Y k : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ ∫ θ in -δ..δ, ‖majorantIntegrand δ k θ *
          (shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ)‖ :=
      by
        rw [heq]
        exact intervalIntegral.norm_integral_le_integral_norm horder
    _ ≤ ∫ θ in -δ..δ, ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖ / δ := by
      apply intervalIntegral.integral_mono_on horder
        (((continuous_majorantIntegrand δ k).mul
          ((continuous_expect_phase _ _).sub (continuous_expect_phase _ _))).norm.intervalIntegrable _ _)
        (((continuous_phase_discrepancy Y H u).div_const δ).intervalIntegrable _ _)
      intro θ hθ
      have habs : |θ| ≤ δ := abs_le.mpr hθ
      change ‖majorantIntegrand δ k θ * (shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ)‖ ≤
        ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖ / δ
      simp only [majorantIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (fourierKernel_nonneg hδ habs), Complex.norm_exp_ofReal_mul_I, mul_one]
      calc
        _ ≤ (1 / δ) * ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖ :=
          mul_le_mul_of_nonneg_right (fourierKernel_le hδ θ) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [intervalIntegral.integral_div]

/-- All level benchmarks fit inside the total mass of the majorant. -/
theorem sum_dyadicOmegaMajorantMean_le_mass {δ : ℝ} (hδ : 0 < δ) (Y : ℕ) (K : Finset ℕ) :
    ∑ k ∈ K, dyadicOmegaMajorantMean δ Y k ≤ fourierMajorantMass δ := by
  unfold dyadicOmegaMajorantMean
  rw [← expect_sum_comm]
  by_cases hY : 0 < Y
  · have hs : (Ico Y (2 * Y)).Nonempty := nonempty_Ico.mpr (by omega)
    rw [← expect_const hs (fourierMajorantMass δ)]
    apply expect_le_expect
    intro n _
    have hinj : Function.Injective (fun k : ℕ => (n.primeFactors.card : ℤ) - (k : ℤ)) := by
      intro a b hab
      change (n.primeFactors.card : ℤ) - (a : ℤ) = (n.primeFactors.card : ℤ) - (b : ℤ) at hab
      omega
    rw [← sum_image (hinj.injOn) (f := fourierMajorant δ)]
    exact (summable_fourierMajorant hδ).sum_le_tsum _ fun j _ => fourierMajorant_nonneg δ j
  · simp [show Y = 0 by omega, (one_le_fourierMajorantMass hδ).trans' (by norm_num : (0 : ℝ) ≤ 1)]

private theorem norm_expect_shift_sub_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    {Y j : ℕ} (hY : 0 < Y) (hj : j ≤ Y) :
    ‖(𝔼 n ∈ Ico Y (2 * Y), f (n + j)) - (𝔼 n ∈ Ico Y (2 * Y), f n)‖ ≤
      2 * (j : ℝ) / Y := by
  simp only [expect_eq_sum_div_card, Nat.card_Ico, show 2 * Y - Y = Y by omega]
  rw [← sub_div, norm_div, Complex.norm_natCast, sum_Ico_add']
  have hsplit₁ := sum_Ico_consecutive f (show Y ≤ Y + j by omega)
    (show Y + j ≤ 2 * Y by omega)
  have hsplit₂ := sum_Ico_consecutive f (show Y + j ≤ 2 * Y by omega)
    (show 2 * Y ≤ 2 * Y + j by omega)
  rw [← hsplit₁, ← hsplit₂]
  rw [show ((∑ x ∈ Ico (Y + j) (2 * Y), f x) + ∑ x ∈ Ico (2 * Y) (2 * Y + j), f x) -
    ((∑ x ∈ Ico Y (Y + j), f x) + ∑ x ∈ Ico (Y + j) (2 * Y), f x) =
    (∑ x ∈ Ico (2 * Y) (2 * Y + j), f x) - ∑ x ∈ Ico Y (Y + j), f x by abel]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  have hsum (a : ℕ) : ‖∑ x ∈ Ico a (a + j), f x‖ ≤ j := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Ico a (a + j), (1 : ℝ) := sum_le_sum (fun n _ => hf n)
      _ = _ := by simp
  linarith [hsum Y, hsum (2 * Y)]

private theorem norm_expect_short_sub_empirical_le {Y H : ℕ} (hY : 0 < Y) (hH : 0 < H)
    (hHY : H ≤ Y) (θ : ℝ) :
    ‖(𝔼 u ∈ Ico Y (2 * Y), shortOmegaPhaseMean H u θ) - dyadicOmegaPhaseMean Y θ‖ ≤
      2 * (H : ℝ) / Y := by
  have hs : (Ico 1 (H + 1)).Nonempty := nonempty_Ico.mpr (by omega)
  unfold shortOmegaPhaseMean
  rw [expect_comm, ← expect_const hs (dyadicOmegaPhaseMean Y θ), ← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  rw [← expect_const hs (2 * (H : ℝ) / Y)]
  apply expect_le_expect
  intro j hj
  have hjH : j ≤ H := by have := (mem_Ico.mp hj).2; omega
  exact (norm_expect_shift_sub_le _ (fun n => (norm_omegaPhase θ n).le) hY (hjH.trans hHY)).trans
    (by gcongr)

theorem expect_shortOmegaPhaseMean_sub_empirical_le {Y H : ℕ} (hY : 0 < Y) (hH : 0 < H)
    (hHY : H ≤ Y) (θ : ℝ) (μ : ℂ) :
    (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ - dyadicOmegaPhaseMean Y θ‖) ≤
      2 * (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ - μ‖) + 2 * (H : ℝ) / Y := by
  let s := Ico Y (2 * Y)
  have hs : s.Nonempty := nonempty_Ico.mpr (by omega)
  have hμ : ‖μ - dyadicOmegaPhaseMean Y θ‖ ≤
      (𝔼 u ∈ s, ‖shortOmegaPhaseMean H u θ - μ‖) + 2 * (H : ℝ) / Y := by
    calc
      _ ≤ ‖μ - (𝔼 u ∈ s, shortOmegaPhaseMean H u θ)‖ +
          ‖(𝔼 u ∈ s, shortOmegaPhaseMean H u θ) - dyadicOmegaPhaseMean Y θ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        apply add_le_add _ (norm_expect_short_sub_empirical_le hY hH hHY θ)
        rw [norm_sub_rev]
        simpa only [expect_sub_distrib, expect_const hs] using
          RCLike.norm_expect_le (K := ℂ) (s := s) (f := fun u => shortOmegaPhaseMean H u θ - μ)
  calc
    _ ≤ 𝔼 u ∈ s, (‖shortOmegaPhaseMean H u θ - μ‖ + ‖μ - dyadicOmegaPhaseMean Y θ‖) := by
      exact expect_le_expect fun u _ => norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [expect_add_distrib, expect_const hs]; linarith

private theorem integral_natFloor {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    (∫ y in (m : ℝ)..(n : ℝ), f ⌊y⌋₊) = ∑ k ∈ Ico m n, f k := by
  have hconst (k : ℕ) :
      Set.EqOn (fun y : ℝ => f ⌊y⌋₊) (fun _ => f k) (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro y hy
    have hfloor : ⌊y⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hy.1.le)).mpr
      ⟨hy.1.le, by simpa using hy.2⟩
    change f ⌊y⌋₊ = f k
    rw [hfloor]
  have hint (k : ℕ) : IntervalIntegrable (fun y : ℝ => f ⌊y⌋₊) volume
      (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    refine (intervalIntegrable_const (c := f k)).congr_uIoo ?_
    rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ k)]
    exact (hconst k).symm
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ)) hmn
    (fun k _ => hint k)]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast Nat.le_succ k) (hconst k)]
  simp

/-- The short-window norms on a block are controlled by the MRT integral
at the block's upper endpoint. -/
theorem expect_norm_shortOmegaPhaseMean_le_mrt {Y H : ℕ} (hY : 0 < Y) (hH : 0 < H)
    (θ : ℝ) :
    (𝔼 u ∈ Ico Y (2 * Y), ‖shortOmegaPhaseMean H u θ‖) ≤
      shortExponentialIntegral (omegaPhase θ) (2 * Y) H 0 / ((H : ℝ) * Y) := by
  have hsum (y : ℝ) (hy : 0 ≤ y) :
      shortExponentialSum (omegaPhase θ) H 0 y =
        ∑ j ∈ Ico 1 (H + 1), omegaPhase θ (⌊y⌋₊ + j) := by
    rw [shortExponentialSum, Nat.floor_add_natCast hy, ← Ico_add_one_right_eq_Icc, sum_Ico_add]
    simp [additiveCharacter, add_comm, add_assoc, add_left_comm]
  let f := fun u : ℕ => ‖∑ j ∈ Ico 1 (H + 1), omegaPhase θ (u + j)‖
  have hint (a b : ℝ) : IntervalIntegrable (fun y : ℝ => f ⌊y⌋₊) volume a b := by
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by simp) ((measurable_of_countable f).comp
      Nat.measurable_floor).aestronglyMeasurable (H : ℝ) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_omegaPhase]
  have hintegral :
      (∫ y in (0 : ℝ)..((2 * Y : ℕ) : ℝ), f ⌊y⌋₊) =
        shortExponentialIntegral (omegaPhase θ) (2 * Y) H 0 := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro y hy
    exact congrArg (fun z : ℂ => ‖z‖) (hsum y hy.1.le).symm
  have hle :
      (∫ y in (Y : ℝ)..((2 * Y : ℕ) : ℝ), f ⌊y⌋₊) ≤
        (∫ y in (0 : ℝ)..((2 * Y : ℕ) : ℝ), f ⌊y⌋₊) :=
    intervalIntegral.integral_mono_interval (by positivity) (by exact_mod_cast (show Y ≤ 2 * Y by omega))
      le_rfl (ae_of_all _ fun _ => norm_nonneg _) (hint _ _)
  rw [integral_natFloor (show Y ≤ 2 * Y by omega) f, hintegral] at hle
  simp only [shortOmegaPhaseMean, expect_eq_sum_div_card, Nat.card_Ico, norm_div,
    Complex.norm_natCast, show H + 1 - 1 = H by omega, show 2 * Y - Y = Y by omega,
    ← sum_div, div_div]
  exact div_le_div_of_nonneg_right hle (by positivity)

end Erdos122.Tau
