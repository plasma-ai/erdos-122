module

public import Erdos122.Tau.MRTInput
public import Erdos122.Tau.WindowBound
import Erdos122.Tau.WindowPhaseEstimate

/-!
# Non-clustering of the divisor function
-/

public section

namespace Erdos122.Tau

/-- The short exponential-sum estimate implies the divisor window bound. -/
theorem tauWindowBound_of_mrt (hmrt : MRTStatement) : TauWindowBound :=
  tauWindowBound_of_phaseComparison (δ := 1 / 4) (by norm_num)
    (fun _ ha => tendsto_tau_omegaPhaseComparisonCost hmrt ha)

/-- The divisor function does not cluster in the sense of Erdős Problem 122. -/
theorem tau_not_clustering : ¬ Clustering (fun n : ℕ => (n.divisors.card : ℝ)) :=
  tau_not_clustering_of_windowBound (tauWindowBound_of_mrt mrt_statement_proved)

end Erdos122.Tau
