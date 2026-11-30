module

public import Erdos122.Statement

/-!
# Bounds for interval hit counts

Enlarging an interval preserves every hit, and the cutoff bounds the number of
positive indices that can contribute.
-/

@[expose] public section

namespace Erdos122

/-- For nonnegative shifts the finite cutoff includes every positive input
whose shifted value lies in the open interval. -/
theorem mem_hit_indices_iff {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n)
    (x h : ℝ) (n : ℕ) :
    n ∈ (Finset.Icc 1 ⌈x + h⌉₊).filter
      (fun i : ℕ => x < (i : ℝ) + f i ∧ (i : ℝ) + f i < x + h) ↔
      0 < n ∧ x < (n : ℝ) + f n ∧ (n : ℝ) + f n < x + h := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, _⟩, hx, hh⟩
    exact ⟨hn, hx, hh⟩
  · rintro ⟨hn, hx, hh⟩
    have hle : (n : ℝ) ≤ (⌈x + h⌉₊ : ℝ) :=
      ((le_add_of_nonneg_right (hf n hn)).trans_lt hh).le.trans (Nat.le_ceil _)
    exact ⟨⟨hn, by exact_mod_cast hle⟩, hx, hh⟩

/-- An integer start and width give at most as many hits as there are positive
indices up to their sum. -/
theorem hits_int_le (f : ℕ → ℝ) (u w : ℕ) : hits f u w ≤ u + w := by
  classical
  unfold hits
  apply le_trans (Finset.card_filter_le ..)
  rw [← Nat.cast_add, Nat.ceil_natCast, Nat.card_Icc]
  omega

/-- Every input counted in an interval is counted in a containing interval. -/
theorem hits_mono_interval {f : ℕ → ℝ} {x h y k : ℝ} (hleft : y ≤ x)
    (hright : x + h ≤ y + k) : hits f x h ≤ hits f y k := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hn1, hnx, hnh⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hn1).1, (Finset.mem_Icc.mp hn1).2.trans (Nat.ceil_mono hright)⟩,
    lt_of_le_of_lt hleft hnx, lt_of_lt_of_le hnh hright⟩

end Erdos122
