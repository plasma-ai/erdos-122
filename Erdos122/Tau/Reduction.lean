module

public import Erdos122.Classification
public import Erdos122.Tau.DyadicBounds

/-!
# Reducing non-clustering of the divisor function to a window estimate

The window estimate `TauWindowBound` is a real-start overload bound at the
single integer width `floor ((log X)^(1/4))` in each dyadic block `[X, 2X)`.
It asks for one fixed integer `C ≥ 2` and a vanishing block proportion of
windows with more than `C` hits per unit of width. With the estimates of
`DyadicBounds`, it gives natural density zero for every obstruction set of the
divisor function with count bound `C`, so the criterion fails and the divisor
function does not cluster.

The proof of the estimate in `WindowBound` uses a fixed nonnegative Fourier
majorant of the exact prime-factor classes, with total mass `M`. MRT controls
the high frequencies and a CRT second moment controls the low frequencies.
After summing over the bounded powerful parts and accounting for the
discarded inputs, the proof works for any fixed integer `C > 3M + 3`.
-/

@[expose] public section

namespace Erdos122.Tau

open Filter MeasureTheory
open scoped Topology

/-- The real-start overload set has measure `o(X)` along dyadic block bases,
for a single fixed integer hit bound. -/
def TauWindowBound : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧
    Tendsto (fun j : ℕ => (volume (tauOverloadStarts C (2 ^ j))).toReal / (2 : ℝ) ^ j)
      atTop (𝓝 0)

/-- The dyadic window estimate suffices for non-clustering of the divisor function. -/
theorem tau_not_clustering_of_windowBound :
    TauWindowBound → ¬ Clustering (fun n : ℕ => (n.divisors.card : ℝ)) := by
  rintro ⟨C, hC, hwindow⟩ hcluster
  have hcrit := (width_classification_proved (fun n _ => Nat.cast_nonneg
    (α := ℝ) n.divisors.card)).mp hcluster
  obtain ⟨L, m, _, _, hpos⟩ := hcrit C hC
  exact hpos (densityZero_tau_obstructions_of_dyadic_overload
    (eventually_mul_card_tauIntegerOverloadStarts_le hwindow) L m)

end Erdos122.Tau
