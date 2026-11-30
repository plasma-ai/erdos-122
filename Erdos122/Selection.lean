module

public import Erdos122.Counts
public import Erdos122.Diagonal

/-!
# Selecting one width from fixed-parameter bounds

Outside the diagonal exceptional set, a failed obstruction supplies a small
width with bounded hit count. On the exceptional set, taking the width at
least as large as the start bounds the hit count by twice the width.
-/

@[expose] public section

namespace Erdos122

/-- If every obstruction set for some bound has density zero, select one
growing integer width whose normalized counts stay bounded. -/
theorem badWidth_of_not_criterion {f : ℕ → ℝ} (h : ¬ Criterion f) : BadWidth f := by
  classical
  obtain ⟨C, hC⟩ := Classical.not_forall.mp h
  have htwo : 2 ≤ C := by
    by_contra hn
    exact hC fun hle => (hn hle).elim
  let E (j : ℕ) := obstructions f C (j + 1) (j + 1)
  have hzero (j : ℕ) : DensityZero (E j) := by
    by_contra hn
    exact hC fun _ => ⟨j + 1, j + 1, Nat.succ_pos _, Nat.succ_pos _, hn⟩
  have hmono : Monotone E := by
    intro i j hij u hu w hw hsmall
    have hle := Nat.succ_le_succ hij
    apply hu w (hle.trans hw)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg w)).trans hsmall
  obtain ⟨s, hs, hS⟩ := densityZero_diagonal E hmono hzero
  have widths (u : ℕ) : ∃ w : ℕ, s u + 1 ≤ w ∧
      (u ∉ E (s u) → ((s u + 1 : ℕ) : ℝ) * w ≤ f u) ∧ hits f u w ≤ C * w := by
    by_cases hu : u ∈ E (s u)
    · let w := max u (s u + 1)
      refine ⟨w, le_max_right _ _, fun hn => (hn hu).elim, ?_⟩
      calc
        hits f u w ≤ u + w := hits_int_le f u w
        _ ≤ w + w := Nat.add_le_add_right (le_max_left _ _) _
        _ = 2 * w := (two_mul _).symm
        _ ≤ C * w := Nat.mul_le_mul_right _ htwo
    · have hex : ∃ w : ℕ, s u + 1 ≤ w ∧
          ((s u + 1 : ℕ) : ℝ) * w ≤ f u ∧ hits f u w ≤ C * w := by
        by_contra hn
        apply hu
        intro w hw hsmall
        exact lt_of_not_ge fun hle => hn ⟨w, hw, hsmall, hle⟩
      obtain ⟨w, hw, hsmall, hcount⟩ := hex
      exact ⟨w, hw, fun _ => hsmall, hcount⟩
  choose w hw hsmall hcount using widths
  refine ⟨C, htwo, w, ?_, ⟨{u | u ∈ E (s u)}, hS, ?_⟩, ⟨0, fun u _ => hcount u⟩⟩
  · intro L
    obtain ⟨N, hN⟩ := hs L
    exact ⟨N, fun u hu => (hN u hu).trans ((Nat.le_succ _).trans (hw u))⟩
  · intro m
    obtain ⟨N, hN⟩ := hs m
    refine ⟨N, fun u hu hgood => ?_⟩
    have hle : m ≤ s u + 1 := (hN u hu).trans (Nat.le_succ _)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg (w u))).trans
      (hsmall u hgood)

end Erdos122
