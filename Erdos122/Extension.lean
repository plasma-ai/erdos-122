module

public import Erdos122.Counts
public import Mathlib.Tactic.Linarith

/-!
# Extending an integer width to real starts

Shortening the width by one leaves room to move the start from its integer
part to the given real start. The positive lower cutoff only affects the
bounded initial range.
-/

@[expose] public section

namespace Erdos122

/-- An eventually bounded integer width supplies a real admissible counterexample. -/
theorem not_clustering_of_badWidth {f : ℕ → ℝ} (h : BadWidth f) : ¬ Clustering f := by
  obtain ⟨C, _, w, hg, ⟨S, hS, hsmall⟩, B, hB⟩ := h
  let F (x : ℝ) : ℝ := max 1 ((w ⌊x⌋₊ : ℝ) - 1)
  have hadmissible : Admissible f F := by
    refine ⟨fun x _ => lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_, S, hS, ?_⟩
    · intro L
      obtain ⟨N, hN⟩ := hg (L + 1)
      refine ⟨N, fun x hx => ?_⟩
      have hl := hN ⌊x⌋₊ (Nat.le_floor hx)
      have hl' : (L : ℝ) + 1 ≤ w ⌊x⌋₊ := by exact_mod_cast hl
      exact le_trans (by linarith : (L : ℝ) ≤ (w ⌊x⌋₊ : ℝ) - 1) (le_max_right ..)
    · intro m
      obtain ⟨N, hN⟩ := hsmall m
      obtain ⟨M, hM⟩ := hg 1
      refine ⟨max N M, fun u hu hs => ?_⟩
      have hw : 1 ≤ (w u : ℝ) := by exact_mod_cast hM u (le_of_max_le_right hu)
      have hF : F u ≤ w u := by
        simp only [F, Nat.floor_natCast, max_le_iff]
        exact ⟨hw, by linarith⟩
      exact (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg m)).trans
        (hN u (le_of_max_le_left hu) hs)
  -- On a sufficiently large tail, the shortened interval is contained in the integer interval.
  intro hc
  obtain ⟨M, hM⟩ := hg 2
  obtain ⟨x, hx, hbig⟩ := hc F hadmissible (2 * C) (max M B)
  have hu := Nat.le_floor hx
  let u := ⌊x⌋₊
  have hw : 2 ≤ (w u : ℝ) := by exact_mod_cast hM u (le_of_max_le_left hu)
  have hF : F x = (w u : ℝ) - 1 := max_eq_right (by linarith)
  have hx₀ : 0 ≤ x := (Nat.cast_nonneg _).trans hx
  have hxu : x < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmono := hits_mono_interval (f := f) (h := F x) (k := (w u : ℝ))
    (Nat.floor_le hx₀ : (u : ℝ) ≤ x) (by
      rw [hF]
      linarith)
  have hb := hmono.trans (hB u (le_of_max_le_right hu))
  have hb' : (hits f x (F x) : ℝ) ≤ (C : ℝ) * (w u : ℝ) := by exact_mod_cast hb
  have hxw : (w u : ℝ) ≤ 2 * F x := by
    rw [hF]
    linarith
  have hle := hb'.trans (mul_le_mul_of_nonneg_left hxw (Nat.cast_nonneg C))
  push_cast at hbig
  linarith

end Erdos122
