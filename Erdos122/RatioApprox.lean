module

public import Erdos122.Statement
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Elementary hypotheses on normalized shifts

Periodic approximations control the mean error of the normalized values.
The small-ratio condition controls the proportion of values near zero.
-/

@[expose] public section

namespace Erdos122

/-- The normalized values of `f` admit nonnegative periodic approximations
with arbitrarily small mean absolute error on positive initial segments. -/
def PeriodicApprox (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : ℕ) (g : ℕ → ℝ),
    0 < P ∧ Function.Periodic g P ∧ (∀ n, 0 ≤ g n) ∧
      ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, |f n / (n : ℝ) - g n| ≤ ε * (N : ℝ)

/-- The upper proportion of positive indices where the normalized value is
below a positive threshold can be made arbitrarily small. -/
def SmallRatioTail (f : ℕ → ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (((Finset.Icc 1 N).filter (fun n => f n < δ * (n : ℝ))).card : ℝ) ≤ ε * (N : ℝ)

/-- Number of positive indices at most `N` whose shifted value is at most `N`. -/
noncomputable def cumulative (f : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) + f n ≤ (N : ℝ))).card

end Erdos122
