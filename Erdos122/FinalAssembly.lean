module

public import Erdos122.Classification
public import Erdos122.Growth
public import Erdos122.LinearCounts
public import Erdos122.Omega
public import Erdos122.PeriodicApprox
public import Erdos122.SigmaApprox
public import Erdos122.Tau
public import Erdos122.TotientApprox

/-!
# Assembly of Erdős Problem 122: a density criterion for growing interval widths

`Classification` proves the equivalence of clustering and the density
criterion. The divisor window estimate in `Tau` uses this equivalence to
deduce non-clustering of the divisor count.

The block construction in `Growth` gives a clustering function below any
nondecreasing diverging bound. For monotone integer shifts, injectivity gives
a bounded hit count per unit of width. The exceptional-width construction in `Omega`
gives bounded normalized counts on a real tail for both prime factor counts.

Periodic mean approximation and control of small normalized values give
another sufficient condition for non-clustering. The totient and divisor
sum each satisfy it.
-/

@[expose] public section

namespace Erdos122

/-- The distinct prime factor count fails to cluster under density-one width smallness. -/
theorem omega_not_clustering_proved :
    ¬ Clustering (fun n : ℕ => (n.primeFactors.card : ℝ)) := by
  obtain ⟨F, hF, N, hN⟩ := omega_admissible_bounded
  intro h
  obtain ⟨x, hx, hbig⟩ := h F hF 7 N
  exact (not_lt_of_ge (hN x hx)) (by simpa using hbig)

/-- Every nondecreasing bound tending to infinity eventually dominates some
positive integer-valued clustering function that tends to infinity. -/
theorem exists_clustering_below_proved {B : ℕ → ℝ} (hmono : Monotone B)
    (hB : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, (L : ℝ) ≤ B n) :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, 0 < f n) ∧
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) ∧
      (∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) ≤ B n) ∧
      Clustering (fun n : ℕ => (f n : ℝ)) := by
  obtain ⟨f, hpos, hgrow, hbound, hcrit⟩ := exists_criterion_below hmono hB
  exact ⟨f, hpos, hgrow, hbound,
    (width_classification_proved (fun n _ => Nat.cast_nonneg (f n))).mpr hcrit⟩

/-- A nondecreasing, positive integer-valued function that tends to infinity
fails to cluster. -/
theorem monotone_not_clustering_proved {f : ℕ → ℕ} (hmono : Monotone f)
    (hpos : ∀ n : ℕ, 0 < n → 0 < f n)
    (hf : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) :
    ¬ Clustering (fun n : ℕ => (f n : ℝ)) :=
  monotone_not_clustering_of_tendsto hmono hpos hf

/-- The prime factor count Ω, with multiplicity, fails to cluster under
density-one width smallness. -/
theorem big_omega_not_clustering_proved :
    ¬ Clustering (fun n : ℕ => (ArithmeticFunction.cardFactors n : ℝ)) := by
  obtain ⟨F, hF, N, hN⟩ := bigOmega_admissible_bounded
  intro h
  obtain ⟨x, hx, hbig⟩ := h F hF 7 N
  exact (not_lt_of_ge (hN x hx)) (by simpa using hbig)

/-- A nonnegative arithmetic function fails to cluster if its normalized
values admit periodic approximations in mean and their lower tail has
arbitrarily small upper proportion near zero. -/
theorem not_clustering_of_periodicApprox {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 0 < n → 0 ≤ f n) (ha : PeriodicApprox f)
    (htail : SmallRatioTail f) : ¬ Clustering f := by
  obtain ⟨κ, hκ, hcount⟩ := cumulative_converges hf ha
  exact not_clustering_of_cumulative_limit hκ hcount htail

/-- Euler's totient fails to cluster under density-one width smallness. -/
theorem totient_not_clustering_proved :
    ¬ Clustering (fun n : ℕ => (Nat.totient n : ℝ)) :=
  not_clustering_of_periodicApprox (fun n _ => Nat.cast_nonneg (Nat.totient n))
    totient_periodicApprox totient_smallRatioTail

/-- The sum of positive divisors fails to cluster under density-one width smallness. -/
theorem sigma_not_clustering_proved :
    ¬ Clustering (fun n : ℕ => (ArithmeticFunction.sigma 1 n : ℝ)) :=
  not_clustering_of_periodicApprox (fun n _ => Nat.cast_nonneg (ArithmeticFunction.sigma 1 n))
    sigma_periodicApprox sigma_smallRatioTail

/-- The number of positive divisors fails to cluster under density-one width smallness. -/
theorem tau_not_clustering_proved : ¬ Clustering (fun n : ℕ => (n.divisors.card : ℝ)) :=
  Tau.tau_not_clustering

end Erdos122
