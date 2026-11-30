module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A Fourier majorant for exact prime-factor levels

The triangular kernel on the frequency interval `[-δ, δ]` gives a
nonnegative, summable weight on the integers with value one at zero.
-/

@[expose] public section

namespace Erdos122.Tau

open MeasureTheory intervalIntegral

/-- The weight majorizing the indicator of the zero integer. -/
noncomputable def fourierMajorant (δ : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 1 else 2 * (1 - Real.cos ((j : ℝ) * δ)) / ((j : ℝ) * δ) ^ 2

/-- The total mass of the majorant on the integer levels. -/
noncomputable def fourierMajorantMass (δ : ℝ) : ℝ :=
  ∑' j : ℤ, fourierMajorant δ j

/-- The Fourier density, integrated only over `[-δ, δ]`. -/
noncomputable def fourierKernel (δ θ : ℝ) : ℝ := (1 - |θ| / δ) / δ

@[simp] theorem fourierMajorant_zero (δ : ℝ) : fourierMajorant δ 0 = 1 := by
  simp [fourierMajorant]

theorem fourierMajorant_nonneg (δ : ℝ) (j : ℤ) : 0 ≤ fourierMajorant δ j := by
  unfold fourierMajorant
  split_ifs
  · norm_num
  · exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)

theorem indicator_le_fourierMajorant (δ : ℝ) (j : ℤ) :
    (if j = 0 then 1 else 0 : ℝ) ≤ fourierMajorant δ j := by
  by_cases hj : j = 0
  · simp [hj]
  · simpa only [ite_eq_right hj] using fourierMajorant_nonneg δ j

theorem summable_fourierMajorant {δ : ℝ} (hδ : 0 < δ) :
    Summable (fourierMajorant δ) := by
  let g (j : ℤ) : ℝ := if j = 0 then 1 else 0
  have hg : Summable g := by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_singleton (0 : ℤ)).subset
    intro j hj
    by_contra hn
    exact hj (ite_eq_right (fun h => hn (Set.mem_singleton_iff.mpr h)))
  have hp := Real.summable_one_div_int_pow.mpr (show 1 < (2 : ℕ) by decide)
  apply Summable.of_nonneg_of_le (fourierMajorant_nonneg δ) _
    (hg.add (hp.mul_left (4 / δ ^ 2)))
  intro j
  by_cases hj : j = 0
  · simp [hj, g]
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  simp only [fourierMajorant, ite_eq_right hj, g, zero_add, mul_pow]
  calc
    _ ≤ 4 / ((j : ℝ) ^ 2 * δ ^ 2) := by
      gcongr
      linarith [Real.neg_one_le_cos ((j : ℝ) * δ)]
    _ = _ := by field_simp

theorem one_le_fourierMajorantMass {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ fourierMajorantMass δ := by
  simpa only [fourierMajorant_zero, fourierMajorantMass] using
    (summable_fourierMajorant hδ).le_tsum (0 : ℤ) (fun j _ => fourierMajorant_nonneg δ j)

theorem fourierKernel_nonneg {δ θ : ℝ} (hδ : 0 < δ) (hθ : |θ| ≤ δ) :
    0 ≤ fourierKernel δ θ := by
  exact div_nonneg (sub_nonneg.mpr ((div_le_one hδ).mpr hθ)) hδ.le

theorem fourierKernel_le {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    fourierKernel δ θ ≤ 1 / δ := by
  exact div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (abs_nonneg θ) hδ.le)) hδ.le

private theorem integral_reflect (f : ℝ → ℝ) (δ : ℝ) :
    (∫ θ in -δ..0, f θ) = ∫ θ in (0 : ℝ)..δ, f (-θ) := by
  symm
  simpa only [neg_zero] using (intervalIntegral.integral_comp_neg f (a := 0) (b := δ))

private theorem integral_cos_weight {δ : ℝ} (hδ : 0 < δ) (j : ℤ) :
    (∫ θ in (0 : ℝ)..δ, fourierKernel δ θ * Real.cos ((j : ℝ) * θ)) =
      fourierMajorant δ j / 2 := by
  have hcongr :
      (∫ θ in (0 : ℝ)..δ, fourierKernel δ θ * Real.cos ((j : ℝ) * θ)) =
        ∫ θ in (0 : ℝ)..δ, (1 - θ / δ) / δ * Real.cos ((j : ℝ) * θ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hδ.le]
    intro θ hθ
    simp only [fourierKernel, abs_of_nonneg hθ.1]
  rw [hcongr]
  by_cases hj : j = 0
  · subst j
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, fourierMajorant_zero]
    have hdiff : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ => t / δ - t ^ 2 / (2 * δ ^ 2)) ((1 - θ / δ) / δ) θ := by
      intro θ
      convert ((hasDerivAt_id θ).div_const δ).sub
        (((hasDerivAt_id θ).pow 2).div_const (2 * δ ^ 2)) using 1
      · ext t
        simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
        field_simp [hδ.ne']
    have hc : Continuous (fun θ : ℝ => (1 - θ / δ) / δ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
      (hc.intervalIntegrable _ _)]
    field_simp [hδ.ne']
    ring
  have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  let a : ℝ := j
  have ha : a ≠ 0 := hj'
  have hdiff : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => (1 - t / δ) * Real.sin (a * t) / (δ * a) -
          Real.cos (a * t) / (δ * a) ^ 2)
        ((1 - θ / δ) / δ * Real.cos (a * θ)) θ := by
    intro θ
    have hl := (hasDerivAt_id θ).const_mul a
    have hw := (hasDerivAt_const θ (1 : ℝ)).sub ((hasDerivAt_id θ).div_const δ)
    have hs := (hw.mul hl.sin).div_const (δ * a)
    have hc := hl.cos.div_const ((δ * a) ^ 2)
    convert hs.sub hc using 1
    · ext t
      simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq, zero_sub, mul_one]
      field_simp [hδ.ne', ha]
      ring
  change (∫ θ in (0 : ℝ)..δ, (1 - θ / δ) / δ * Real.cos (a * θ)) = _
  have hc : Continuous (fun θ : ℝ => (1 - θ / δ) / δ * Real.cos (a * θ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdiff x)
    (hc.intervalIntegrable _ _)]
  simp only [fourierMajorant, ite_eq_right hj, mul_zero, Real.sin_zero, Real.cos_zero, zero_div,
    div_self hδ.ne', sub_self, zero_mul, zero_sub]
  change -(Real.cos (a * δ) / (δ * a) ^ 2) - -(1 / (δ * a) ^ 2) =
    2 * (1 - Real.cos (a * δ)) / (a * δ) ^ 2 / 2
  rw [mul_comm δ a]
  ring

/-- Fourier representation on the fixed interval of frequencies. -/
theorem fourierMajorant_eq_integral {δ : ℝ} (hδ : 0 < δ) (j : ℤ) :
    (fourierMajorant δ j : ℂ) = ∫ θ in -δ..δ,
      (fourierKernel δ θ : ℂ) * Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  let f (θ : ℝ) : ℂ :=
    (fourierKernel δ θ : ℂ) * Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by unfold f fourierKernel; fun_prop
  have hr (θ : ℝ) : (f θ).re = fourierKernel δ θ * Real.cos ((j : ℝ) * θ) := by
    dsimp only [f]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hi (θ : ℝ) : (f θ).im = fourierKernel δ θ * Real.sin ((j : ℝ) * θ) := by
    dsimp only [f]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hre (θ : ℝ) : (f (-θ)).re = (f θ).re := by
    simp only [hr, fourierKernel, abs_neg, mul_neg, Real.cos_neg]
  have him (θ : ℝ) : (f (-θ)).im = -(f θ).im := by
    simp only [hi, fourierKernel, abs_neg, mul_neg, Real.sin_neg]
  have hcr : Continuous (fun θ => (f θ).re) := Complex.continuous_re.comp hf
  have hci : Continuous (fun θ => (f θ).im) := Complex.continuous_im.comp hf
  change (fourierMajorant δ j : ℂ) = ∫ θ in -δ..δ, f θ
  apply Complex.ext
  · have h : (∫ θ in -δ..δ, (f θ).re) = (∫ θ in -δ..δ, f θ).re :=
      intervalIntegral_re (hf.intervalIntegrable _ _)
    rw [Complex.ofReal_re, ← h,
      ← integral_add_adjacent_intervals (hcr.intervalIntegrable (-δ) 0)
        (hcr.intervalIntegrable 0 δ), integral_reflect]
    simp_rw [hre, hr]
    rw [integral_cos_weight hδ]
    ring
  · have h : (∫ θ in -δ..δ, (f θ).im) = (∫ θ in -δ..δ, f θ).im :=
      intervalIntegral_im (hf.intervalIntegrable _ _)
    rw [Complex.ofReal_im, ← h,
      ← integral_add_adjacent_intervals (hci.intervalIntegrable (-δ) 0)
        (hci.intervalIntegrable 0 δ), integral_reflect]
    simp_rw [him, intervalIntegral.integral_neg, neg_add_cancel]

end Erdos122.Tau
