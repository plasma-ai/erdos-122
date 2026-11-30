module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
import Erdos122.Analytic.ZeroFreeRegion
import PrimeNumberTheoremAnd.Erdos970.MediumPNT

/-!
# The prime number theorem with classical error term

The classical zero-free region and logarithmic derivative bound supply the
parameters for the PNT+ contour theorem. The Chebyshev sum uses the indexing
convention of the MRT importers.
-/

@[expose] public section

namespace Erdos970

open _root_.Asymptotics _root_.Filter

/-- The second Chebyshev function with the original finite-sum indexing. -/
noncomputable def ChebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range ⌊x + 1⌋₊, ArithmeticFunction.vonMangoldt n

/-- The classical prime number theorem for Chebyshev's second function. -/
theorem Strong_PNT : ∃ c > 0, (ChebyshevPsi - id) =O[atTop]
    fun x => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 2)) := by
  obtain ⟨c, hc, h⟩ := GenStrengthPNT Erdos122.classical_zeta_analytic_input
    (by norm_num) (by norm_num)
  rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
  refine ⟨c, hc, h.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  change Chebyshev.psi x - x = ChebyshevPsi x - x
  rw [ChebyshevPsi, Chebyshev.psi_eq_sum_Icc, Nat.floor_add_one hx,
    Nat.range_succ_eq_Icc_zero]

end Erdos970
