module

public import Erdos122.Extension
public import Erdos122.Necessity
public import Erdos122.Rounding
public import Erdos122.Selection

/-!
# Classification by the density criterion

Clustering and the criterion each fail exactly when some integer width keeps
the number of hits per unit of width bounded (`BadWidth`). `Rounding` and
`Extension` prove this for clustering, and `Necessity` and `Selection` for the
criterion. The equivalence holds for every real-valued `f`.
-/

@[expose] public section

namespace Erdos122

/-- A nonnegative arithmetic function clusters, in the growing-width formulation of Erdős
Problem 122 stated on Plasma AI's wiki, exactly when it satisfies the density criterion. -/
theorem width_classification_proved {f : ℕ → ℝ} (_hf : ∀ n : ℕ, 0 < n → 0 ≤ f n) :
    Clustering f ↔ Criterion f := by
  classical
  constructor
  · intro h
    by_contra h'
    exact not_clustering_of_badWidth (badWidth_of_not_criterion h') h
  · intro h
    by_contra h'
    exact not_criterion_of_badWidth (badWidth_of_not_clustering h') h

end Erdos122
