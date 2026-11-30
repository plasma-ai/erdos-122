module

public import Erdos122.Counts
public import Mathlib.Tactic.Linarith

/-!
# Rounding a width at integer starts

Rounding down removes hits from the interval. Once the real width is at least
one, it is at most twice its integer part, so the normalized counts stay bounded.
-/

@[expose] public section

namespace Erdos122

/-- A real width with bounded normalized counts yields an integer width
with the same growth and smallness properties. -/
theorem badWidth_of_not_clustering {f : ℕ → ℝ} (h : ¬ Clustering f) : BadWidth f := by
  classical
  obtain ⟨F, hF⟩ := Classical.not_forall.mp h
  obtain ⟨⟨_, hgrows, S, hS, hsmall⟩, hF⟩ := Classical.not_imp.mp hF
  obtain ⟨C, hC⟩ := Classical.not_forall.mp hF
  obtain ⟨N, hN⟩ := Classical.not_forall.mp hC
  let w (u : ℕ) : ℕ := ⌊F u⌋₊
  have hwgrows : ∀ L : ℕ, ∃ N : ℕ, ∀ u ≥ N, L ≤ w u := by
    intro L
    obtain ⟨M, hM⟩ := hgrows L
    exact ⟨M, fun u hu => Nat.le_floor (hM u (by exact_mod_cast hu))⟩
  obtain ⟨M, hM⟩ := hgrows 1
  have hfloor (u : ℕ) (hu : M ≤ u) : (w u : ℝ) ≤ F u := by
    have hone := hM u (by exact_mod_cast hu)
    exact Nat.floor_le (by simpa using le_trans (Nat.cast_nonneg 1) hone)
  refine ⟨2 * C + 2, by omega, w, hwgrows, ⟨S, hS, ?_⟩, ?_⟩
  · intro m
    obtain ⟨K, hK⟩ := hsmall m
    refine ⟨max M K, fun u hu hus => ?_⟩
    exact (mul_le_mul_of_nonneg_left (hfloor u (le_of_max_le_left hu))
      (Nat.cast_nonneg m)).trans (hK u (le_of_max_le_right hu) hus)
  · refine ⟨max M N, fun u hu => ?_⟩
    have huM := le_of_max_le_left hu
    have huN : (N : ℝ) ≤ (u : ℝ) := by exact_mod_cast le_of_max_le_right hu
    have hbound : (hits f u (F u) : ℝ) ≤ (C : ℝ) * F u :=
      le_of_not_gt (fun hgt => hN ⟨u, huN, hgt⟩)
    have hmono := hits_mono_interval (f := f) (le_refl (u : ℝ))
      (add_le_add_right (hfloor u huM) (u : ℝ))
    have hmono' : (hits f u (w u) : ℝ) ≤ (hits f u (F u) : ℝ) := by
      exact_mod_cast hmono
    have hw1 : (1 : ℝ) ≤ (w u : ℝ) := by
      exact_mod_cast (Nat.le_floor (hM u (by exact_mod_cast huM)))
    have hupper : F u ≤ 2 * (w u : ℝ) := by
      have hlt : F u < (w u : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hreal := (hmono'.trans hbound).trans
      (mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg C))
    have hfinal : (hits f u (w u) : ℝ) ≤ ((2 * C + 2 : ℕ) : ℝ) * (w u : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hfinal

end Erdos122
