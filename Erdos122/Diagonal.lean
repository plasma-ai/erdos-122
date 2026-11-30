module

public import Erdos122.Statement
public import Mathlib.Data.Nat.Find

/-!
# A diagonal union of density-zero sets

Each set of an increasing sequence of density-zero sets is used only from a
start beyond which its counts are small. The stage at a start is the largest
index whose cutoff has passed, so the stages grow and the diagonal exceptional
set still has density zero.
-/

@[expose] public section

namespace Erdos122

/-- An increasing sequence of density-zero sets admits stages tending to infinity
whose diagonal exceptional set still has density zero. -/
theorem densityZero_diagonal (E : ℕ → Set ℕ) (hm : Monotone E)
    (hz : ∀ j, DensityZero (E j)) :
    ∃ s : ℕ → ℕ, (∀ L : ℕ, ∃ N : ℕ, ∀ u ≥ N, L ≤ s u) ∧
      DensityZero {u | u ∈ E (s u)} := by
  classical
  choose cutoff hcutoff using fun j => hz j j
  let stage (u : ℕ) := Nat.findGreatest (fun j => cutoff j ≤ u) u
  have hmono : Monotone stage := by
    intro u v huv
    exact Nat.findGreatest_mono (fun _ hj => le_trans hj huv) huv
  have hstage (k n : ℕ) (hn : max k (cutoff k) ≤ n) : k ≤ stage n :=
    Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  refine ⟨stage, fun k => ⟨max k (cutoff k), hstage k⟩, ?_⟩
  intro k
  refine ⟨max k (cutoff k), ?_⟩
  intro n hn
  have hbound : cutoff (stage n) ≤ n :=
    Nat.findGreatest_spec (P := fun j => cutoff j ≤ n)
      ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  -- Every earlier exceptional point belongs to the stage used at n.
  have hsub : (Finset.range n).filter (fun u => u ∈ E (stage u)) ⊆
      (Finset.range n).filter (fun u => u ∈ E (stage n)) := by
    intro u hu
    obtain ⟨hur, hue⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hur, hm (hmono (Nat.le_of_lt (Finset.mem_range.mp hur))) hue⟩
  exact (Nat.mul_le_mul (hstage k n hn) (Finset.card_le_card hsub)).trans
    (hcutoff (stage n) n hbound)

end Erdos122
