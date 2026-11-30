module

public import Erdos122.Counts
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.Linarith

/-!
# Local counts for nonnegative integer shifts

The inputs with large deviations can produce too many hits at only a small
number of starts. The other inputs contributing at any start fit in a short
interval of indices.
-/

@[expose] public section

open Finset

namespace Erdos122

/-- Positive inputs up to `X` whose shift is more than `H` from `A`. -/
noncomputable def shiftDeviations (g : ℕ → ℕ) (X : ℕ) (A : ℝ) (H : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter (fun n => (H : ℝ) < |(g n : ℝ) - A|)

/-- The shifted value of `n` is in the integer window `(u, u + H + 1)`. -/
def shiftWindow (g : ℕ → ℕ) (H u n : ℕ) : Prop :=
  u < n + g n ∧ n + g n < u + H + 1

instance (g : ℕ → ℕ) (H u n : ℕ) : Decidable (shiftWindow g H u n) :=
  inferInstanceAs (Decidable
    (u < n + g n ∧ n + g n < u + H + 1))

/-- Starts in `U` with more than `H + 1` hits from the exceptional inputs `D`. -/
noncomputable def exceptionalShiftStarts (g : ℕ → ℕ) (U D : Finset ℕ) (H : ℕ) : Finset ℕ := by
  classical
  exact U.filter (fun u => H + 1 < (D.filter (shiftWindow g H u)).card)

private theorem shiftWindows_card_le (g : ℕ → ℕ) (U : Finset ℕ) (H n : ℕ) :
    (U.filter (fun u => shiftWindow g H u n)).card ≤ H + 1 := by
  classical
  let y := n + g n
  calc
    _ ≤ (Icc 1 H).card := by
      apply card_le_card_of_injOn (fun u => y - u)
      · intro u hu
        have hu' : u < y ∧ y < u + H + 1 := (mem_filter.mp hu).2
        change y - u ∈ Icc 1 H
        rw [mem_Icc]
        dsimp [y] at hu' ⊢
        omega
      · intro u hu v hv huv
        have hu' : u < y := (mem_filter.mp hu).2.1
        have hv' : v < y := (mem_filter.mp hv).2.1
        dsimp at huv
        omega
    _ ≤ H + 1 := by simp

/-- Double counting the start-input pairs bounds the number of exceptional starts. -/
theorem exceptionalShiftStarts_card_le (g : ℕ → ℕ) (U D : Finset ℕ) (H : ℕ) :
    (exceptionalShiftStarts g U D H).card ≤ D.card := by
  classical
  let E := exceptionalShiftStarts g U D H
  have hcard : E.card * (H + 1) ≤ D.card * (H + 1) := calc
    _ = ∑ _u ∈ E, (H + 1) := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ u ∈ E, (D.filter (shiftWindow g H u)).card := by
      apply sum_le_sum
      intro u hu
      exact (mem_filter.mp hu).2.le
    _ = ∑ u ∈ E, ∑ n ∈ D, (if shiftWindow g H u n then 1 else 0 : ℕ) := by
      exact sum_congr rfl (fun u _ => (sum_boole (R := ℕ) (shiftWindow g H u) D).symm)
    _ = ∑ n ∈ D, ∑ u ∈ E, (if shiftWindow g H u n then 1 else 0 : ℕ) := sum_comm
    _ = ∑ n ∈ D, (E.filter (fun u => shiftWindow g H u n)).card := by
      exact sum_congr rfl (fun n _ => sum_boole (R := ℕ) (fun u => shiftWindow g H u n) E)
    _ ≤ ∑ _n ∈ D, (H + 1) := sum_le_sum (fun n _ => shiftWindows_card_le g E H n)
    _ = _ := sum_const_nat (fun _ _ => rfl)
  exact Nat.le_of_mul_le_mul_right hcard (Nat.zero_lt_succ H)

private theorem shift_hits_eq_window_card {g : ℕ → ℕ} {X H u : ℕ} (hX : u + H + 1 ≤ X) :
    hits (fun n : ℕ => (g n : ℝ)) u ((H : ℝ) + 1) =
      ((Icc 1 X).filter (shiftWindow g H u)).card := by
  classical
  unfold hits
  have hcast : (u : ℝ) + ((H : ℝ) + 1) = ((u + H + 1 : ℕ) : ℝ) := by
    push_cast
    exact (add_assoc _ _ _).symm
  rw [hcast, Nat.ceil_natCast]
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, mem_Icc, shiftWindow]
  constructor
  · rintro ⟨⟨hn, hnX⟩, hlo, hhi⟩
    exact ⟨⟨hn, hnX.trans hX⟩, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · rintro ⟨⟨hn, _⟩, hlo, hhi⟩
    exact ⟨⟨hn, by omega⟩, by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private theorem usual_shift_hits_le (g : ℕ → ℕ) (X H u : ℕ) (A : ℝ) :
    (((Icc 1 X).filter (shiftWindow g H u)).filter
      (fun n => ¬ ((H : ℝ) < |(g n : ℝ) - A|))).card ≤ 3 * H := by
  classical
  let a : ℤ := (u : ℤ) + 1 - ⌊A⌋ - H
  let b : ℤ := (u : ℤ) + 2 * (H : ℤ) - ⌊A⌋
  calc
    _ ≤ (Icc a b).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n : ℤ))
      · intro n hn
        obtain ⟨hnwin, hndev⟩ := mem_filter.mp hn
        have hwin := (mem_filter.mp hnwin).2
        unfold shiftWindow at hwin
        have hdev := abs_le.mp (le_of_not_gt hndev)
        have hlo : (⌊A⌋ : ℤ) - H ≤ (g n : ℤ) := by
          exact_mod_cast (show ((⌊A⌋ : ℤ) : ℝ) - H ≤ (g n : ℝ) by
            linarith [Int.floor_le A, hdev.1])
        have hhi : (g n : ℤ) < ⌊A⌋ + (H : ℤ) + 1 := by
          exact_mod_cast (show (g n : ℝ) < ((⌊A⌋ : ℤ) : ℝ) + H + 1 by
            linarith [Int.lt_floor_add_one A, hdev.2])
        apply mem_Icc.mpr
        dsimp [a, b]
        omega
      · intro n _ m _ hnm
        exact Int.ofNat_inj.mp hnm
    _ = 3 * H := by
      rw [Int.card_Icc]
      dsimp [a, b]
      omega

/-- At an ordinary start, the window of width `H + 1` has at most `7H` hits. -/
theorem shift_hits_le {g : ℕ → ℕ} {U : Finset ℕ} {X H u : ℕ} {A : ℝ}
    (hu : u ∉ exceptionalShiftStarts g U (shiftDeviations g X A H) H) (huU : u ∈ U)
    (hH : 1 ≤ H) (hX : u + H + 1 ≤ X) :
    hits (fun n : ℕ => (g n : ℝ)) u ((H : ℝ) + 1) ≤ 7 * H := by
  classical
  rw [shift_hits_eq_window_card hX]
  let W := (Icc 1 X).filter (shiftWindow g H u)
  change W.card ≤ 7 * H
  let dev (n : ℕ) : Prop := (H : ℝ) < |(g n : ℝ) - A|
  have hbad : (W.filter dev).card ≤ H + 1 := by
    have heq : W.filter dev = (shiftDeviations g X A H).filter (shiftWindow g H u) := by
      ext n
      simp only [W, dev, shiftDeviations, mem_filter]
      tauto
    rw [heq]
    apply le_of_not_gt
    intro h
    exact hu (mem_filter.mpr ⟨huU, h⟩)
  have hgood : (W.filter (fun n => ¬ dev n)).card ≤ 3 * H := usual_shift_hits_le g X H u A
  have hsplit := card_filter_add_card_filter_not (s := W) dev
  omega

/-- Positive inputs up to `X` whose distinct prime-factor count deviates from `A`. -/
noncomputable def omegaDeviations (X : ℕ) (A : ℝ) (H : ℕ) : Finset ℕ :=
  shiftDeviations (fun n => n.primeFactors.card) X A H

/-- The value shifted by the distinct prime-factor count falls in the integer window. -/
def omegaWindow (H u n : ℕ) : Prop :=
  shiftWindow (fun n => n.primeFactors.card) H u n

instance (H u n : ℕ) : Decidable (omegaWindow H u n) :=
  inferInstanceAs (Decidable (shiftWindow (fun n => n.primeFactors.card) H u n))

/-- Starts with more than `H + 1` hits from the exceptional inputs `D` for `ω`. -/
noncomputable def omegaExceptionalStarts (U D : Finset ℕ) (H : ℕ) : Finset ℕ :=
  exceptionalShiftStarts (fun n => n.primeFactors.card) U D H

/-- For `ω`, double counting bounds exceptional starts by exceptional inputs. -/
theorem omegaExceptionalStarts_card_le (U D : Finset ℕ) (H : ℕ) :
    (omegaExceptionalStarts U D H).card ≤ D.card :=
  exceptionalShiftStarts_card_le (fun n => n.primeFactors.card) U D H

/-- At an ordinary start for `ω`, the window of width `H + 1` has at most `7H` hits. -/
theorem omega_hits_le {U : Finset ℕ} {X H u : ℕ} {A : ℝ}
    (hu : u ∉ omegaExceptionalStarts U (omegaDeviations X A H) H) (huU : u ∈ U)
    (hH : 1 ≤ H) (hX : u + H + 1 ≤ X) :
    hits (fun n : ℕ => (n.primeFactors.card : ℝ)) u ((H : ℝ) + 1) ≤ 7 * H :=
  shift_hits_le hu huU hH hX

end Erdos122
