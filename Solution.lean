module

public import Erdos122.FinalAssembly

/-!
# Proof of Erdős Problem 122: a density criterion for growing interval widths

Comparator checks the eight theorems in this module against the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

namespace Erdos122

/-- A nonnegative arithmetic function clusters, in the growing-width formulation of Erdős
Problem 122 stated on Plasma AI's wiki, exactly when it satisfies the density criterion. -/
theorem width_classification {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n) :
    Clustering f ↔ Criterion f :=
  width_classification_proved hf

/-- The distinct prime factor count ω fails to cluster under density-one width smallness. -/
theorem omega_not_clustering : ¬ Clustering (fun n : ℕ => (n.primeFactors.card : ℝ)) :=
  omega_not_clustering_proved

/-- Every nondecreasing bound tending to infinity eventually dominates some
positive integer-valued clustering function that tends to infinity. -/
theorem exists_clustering_below {B : ℕ → ℝ} (hmono : Monotone B)
    (hB : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, (L : ℝ) ≤ B n) :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, 0 < f n) ∧
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) ∧
      (∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) ≤ B n) ∧
      Clustering (fun n : ℕ => (f n : ℝ)) :=
  exists_clustering_below_proved hmono hB

/-- A nondecreasing, positive integer-valued function that tends to infinity
fails to cluster. -/
theorem monotone_not_clustering {f : ℕ → ℕ} (hmono : Monotone f)
    (hpos : ∀ n : ℕ, 0 < n → 0 < f n)
    (hf : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) :
    ¬ Clustering (fun n : ℕ => (f n : ℝ)) :=
  monotone_not_clustering_proved hmono hpos hf

/-- The prime factor count Ω, with multiplicity, fails to cluster under
density-one width smallness. -/
theorem big_omega_not_clustering :
    ¬ Clustering (fun n : ℕ => (ArithmeticFunction.cardFactors n : ℝ)) :=
  big_omega_not_clustering_proved

/-- Euler's totient fails to cluster under density-one width smallness. -/
theorem totient_not_clustering : ¬ Clustering (fun n : ℕ => (Nat.totient n : ℝ)) :=
  totient_not_clustering_proved

/-- The sum of positive divisors fails to cluster under density-one width smallness. -/
theorem sigma_not_clustering :
    ¬ Clustering (fun n : ℕ => (ArithmeticFunction.sigma 1 n : ℝ)) :=
  sigma_not_clustering_proved

/-- The number of positive divisors fails to cluster under density-one width smallness. -/
theorem tau_not_clustering : ¬ Clustering (fun n : ℕ => (n.divisors.card : ℝ)) :=
  tau_not_clustering_proved

end Erdos122
