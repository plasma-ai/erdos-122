module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statement of Erdős Problem 122: a density criterion for growing interval widths

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly. `BadWidth`, an integer
width that keeps the normalized counts bounded, is a local addition used by the
proof.
-/

@[expose] public section

namespace Erdos122

/-- Natural density zero, measured on the initial segments `[0, n)`. -/
def DensityZero (S : Set ℕ) : Prop := by
  classical
  exact ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    k * ((Finset.range n).filter (fun u => u ∈ S)).card ≤ n

/-- Number of positive indices with shifted value in the open interval `(x, x+h)`.
For nonnegative `f`, every hit has index below the right endpoint. -/
noncomputable def hits (f : ℕ → ℝ) (x h : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌈x + h⌉₊).filter
    (fun n : ℕ => x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h)).card

/-- A positive width grows to infinity at real starts. Its ratio to `f`
tends to zero at integer starts outside one set of density zero. -/
def Admissible (f : ℕ → ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → 0 < F x) ∧
  (∀ L : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → (L : ℝ) ≤ F x) ∧
  ∃ S : Set ℕ, DensityZero S ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ u ≥ N, u ∉ S →
    (m : ℝ) * F u ≤ f u

/-- Every admissible width has arbitrarily large normalized counts on every tail. -/
def Clustering (f : ℕ → ℝ) : Prop :=
  ∀ F : ℝ → ℝ, Admissible f F → ∀ C N : ℕ, ∃ x : ℝ,
    (N : ℝ) ≤ x ∧ (C : ℝ) * F x < (hits f x (F x) : ℝ)

/-- Starts where every integer width between `L` and `f u / m` gives more
than `C` hits per unit of width. The criterion uses positive `m`. -/
def obstructions (f : ℕ → ℝ) (C L m : ℕ) : Set ℕ :=
  {u | ∀ w : ℕ, L ≤ w → (m : ℝ) * (w : ℝ) ≤ f u → C * w < hits f u w}

/-- For every count bound, some fixed minimum width and scale give an
obstruction set of positive upper natural density. -/
def Criterion (f : ℕ → ℝ) : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∃ L m : ℕ, 1 ≤ L ∧ 1 ≤ m ∧
    ¬ DensityZero (obstructions f C L m)

/-- An integer width witnessing eventual boundedness of the normalized counts. -/
def BadWidth (f : ℕ → ℝ) : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∃ w : ℕ → ℕ,
    (∀ L : ℕ, ∃ N : ℕ, ∀ u ≥ N, L ≤ w u) ∧
    (∃ S : Set ℕ, DensityZero S ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ u ≥ N, u ∉ S →
      (m : ℝ) * (w u : ℝ) ≤ f u) ∧
    (∃ N : ℕ, ∀ u ≥ N, hits f u (w u) ≤ C * w u)

end Erdos122
