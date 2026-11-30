module

public import Erdos122.Statement
public import Mathlib.Data.Finset.Card

/-!
# A bounded width defeats the fixed-parameter criterion

For each pair of fixed parameters, the witness width is eventually admissible
outside its density-zero exceptional set. Only that set and a finite prefix
can contribute obstructions.
-/

@[expose] public section

namespace Erdos122

private theorem densityZero_of_eventual_subset {S T : Set ℕ} (hS : DensityZero S)
    (N : ℕ) (hsub : ∀ u ≥ N, u ∈ T → u ∈ S) : DensityZero T := by
  classical
  intro k
  obtain ⟨M, hM⟩ := hS (2 * k)
  refine ⟨max M (2 * k * N), ?_⟩
  intro n hn
  have hcover : (Finset.range n).filter (fun u => u ∈ T) ⊆
      Finset.range N ∪ (Finset.range n).filter (fun u => u ∈ S) := by
    intro u hu
    obtain ⟨hur, huT⟩ := Finset.mem_filter.mp hu
    by_cases h : u < N
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hur, hsub u (Nat.le_of_not_gt h) huT⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have htail := hM n ((le_max_left _ _).trans hn)
  have hprefix : 2 * k * N ≤ n := (le_max_right _ _).trans hn
  rw [Nat.mul_assoc] at htail hprefix
  have hboth := Nat.mul_le_mul_left k hcard
  rw [Nat.mul_add] at hboth
  omega

/-- A bounded admissible integer width forces every obstruction set for its
count bound to have upper natural density zero. -/
theorem not_criterion_of_badWidth {f : ℕ → ℝ} (h : BadWidth f) : ¬ Criterion f := by
  obtain ⟨C, hC, w, hgrow, ⟨S, hS, hsmall⟩, B, hbound⟩ := h
  intro hcrit
  obtain ⟨L, m, _, _, hpos⟩ := hcrit C hC
  obtain ⟨A, hA⟩ := hgrow L
  obtain ⟨D, hD⟩ := hsmall m
  apply hpos (densityZero_of_eventual_subset hS (max (max A D) B) ?_)
  intro u hu hobs
  simp only [max_le_iff] at hu
  by_contra hout
  exact (Nat.not_lt_of_ge (hbound u hu.2)) (hobs (w u) (hA u hu.1.1) (hD u hu.1.2 hout))

end Erdos122
