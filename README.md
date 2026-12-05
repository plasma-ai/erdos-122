# Erdős Problem 122: a density criterion for growing interval widths

This Lean 4 project concerns [Erdős Problem 122](https://www.erdosproblems.com/122), as cataloged by Thomas F. Bloom. The problem asks which functions `f` have the following property: for every width `F` with `F(n)/f(n) → 0` for almost all `n`, the number of `n` with `x < n + f(n) < x + F(x)`, divided by `F(x)`, is arbitrarily large at arbitrarily large `x`. Read literally, with integer starts `x`, this wording makes every positive integer-valued `f` fail, as a [comment in the problem's thread](https://www.erdosproblems.com/forum/thread/122#post-8063) observed. This project gives a partial answer to the [modified statement](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122) on erdosproblems.ai, Plasma AI's wiki, which adds the condition `F(x) → ∞`. Among the results below, it proves that `ω`, `Ω`, `φ`, `σ` and `τ` do not have the property, and it proves an equivalent criterion, which by itself decides no function. Because `F(n)/f(n) → 0` is required only for almost all `n`, the widths built here grow as large as the start on a set of starts of density zero, so the failure of `ω` and `τ` does not contradict Erdős's report of intervals with large counts for them, which may lie in that set.

Fix a nonnegative real-valued function `f` on the positive integers. A **hit** at a real start `x` and width `h` is an index `n ≥ 1` with `x < n + f(n) < x + h`. Each such index counts once. A width `F` is admissible if it is positive at positive starts, tends to infinity at real starts, and has one set of integers of natural density zero such that, for every positive integer `m`, `m F(u) ≤ f(u)` at all large integer starts `u` outside it. These inequalities express `F(u)/f(u) → 0` for almost all `u` and force `f(u) > 0` there. On the exceptional set they do not restrict `F`. Say that `f` clusters if every admissible width has unboundedly many hits per unit of width at arbitrarily large real starts. The Lean development proves:

**Theorem.** `f` clusters if and only if, for each integer count bound `C ≥ 2`, there are positive integers `L` and `m` for which the following set of integer starts `u`, the obstruction set, has positive upper natural density:

> every integer width `w` with `L ≤ w ≤ f(u)/m` gives more than `C w` hits at the start `u`.

A start with no width in this range satisfies the condition. When no admissible width exists, clustering holds vacuously.

It also proves that the distinct prime factor count `ω`, the prime factor count with multiplicity `Ω`, Euler's totient `φ`, the sum of divisors `σ` and the divisor count `τ` all fail to cluster: for each of them, some admissible width has a bounded number of hits per unit of width at every sufficiently large real start. Clustering functions can grow arbitrarily slowly: for every nondecreasing real-valued bound `B(n) → ∞`, there is a positive integer-valued clustering function `f(n) → ∞` with `f(n) ≤ B(n)` eventually. Every nondecreasing positive integer-valued `f(n) → ∞` fails to cluster.

The widths built here for `ω`, `Ω`, `φ`, `σ` and `τ` are at least of the order of the start at the exceptional starts where they are widened. The statements do not address the catalog's wording without `F(x) → ∞`, widths required to be monotone, or the existence of the intervals that Erdős reported for `τ` and `ω`.

`Challenge.lean` states the eight theorems with only Mathlib imports, and `Solution.lean` proves them. Comparator checks them against `Challenge.lean`.

The arguments are Plasma AI's, apart from the inputs credited below. Plasma AI found the proofs and wrote the Lean formalization with AI agents, which also ported the vendored libraries. Plasma AI has reviewed the proof internally. The [blueprint](blueprint/proof.md) states the proofs in prose, following the Lean development module by module. `formalization.yaml` records the models and tools used in each phase.

## The argument

Both sides of the equivalence are compared with an integer counterexample: integer widths `w(u)` at integer starts that grow to infinity, satisfy `w(u)/f(u) → 0` off a set of density zero, and give at most `C w(u)` hits at every large start.

**Real and integer starts.** If clustering fails for an admissible `F`, rounding `F(u)` down gives an integer counterexample, because a width at least one is at most twice its integer part. Conversely, an integer counterexample gives the admissible width `F(x) = max(1, w(⌊x⌋) − 1)`, whose interval at `x` fits inside the integer interval at `⌊x⌋`.

**Integer counterexamples and the criterion.** An integer counterexample with constant `C` puts every obstruction set for `C` inside its density-zero exceptional set, up to finitely many starts, so the criterion fails. Conversely, if every obstruction set for some `C` has density zero, a diagonal choice of stages, growing slowly enough that their union keeps density zero, selects at each start a width that is small relative to `f(u)` and has few hits. On the exceptional starts a width at least the start itself has at most twice its width in hits.

**The distinct prime factor count.** Counting multiples of primes and of products of distinct primes gives the variance bound `∑_{1 ≤ n ≤ X} (ω(n) − A(X))² ≤ 3 X A(X)`, where `A(X) = ∑_{p ≤ X} 1/p` sums over primes. On each dyadic block, a width of order `A(X)^(3/4)` exceeds most deviations. A double count bounds the starts whose windows contain too many deviant inputs. Widening the windows at those starts gives at most seven hits per unit of width at every sufficiently large real start, and the union of the exceptional starts and deviant inputs has natural density zero. The Lean proof formalizes [Plasma AI's public construction of October 19, 2026](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122/claims/2026_10_19_plasma_ai).

**The prime factor count with multiplicity.** Grouping integers by the square root of their largest square divisor gives a second moment of order `X` for `Ω − ω`. Combining this with the bound for `ω` gives a variance bound of order `X (1 + A(X))` for `Ω` about the same center. The same exceptional-width argument applies.

**Arbitrarily slow growth.** A block construction gives many inputs the same shifted value while keeping all shifts in the block below the bound `B`. For any fixed count bound, infinitely many stages contain a positive fraction of starts whose windows force the required count. For a nondecreasing integer-valued function, the shifted map is strictly increasing. An integer window of width `w` therefore contains at most `w` hits, and `w(u) = ⌊√f(u)⌋` gives an integer counterexample.

**The totient and divisor sum.** The general theorem `not_clustering_of_periodicApprox` shows that a nonnegative function fails to cluster if `f(n)/n` admits periodic approximations with arbitrarily small mean absolute error and the upper proportion of its values near zero can be made arbitrarily small. Periodic approximation makes the cumulative count of `n + f(n) ≤ X` asymptotically linear, so widths that are small fixed fractions of the start defeat the criterion. Truncating the totient's prime product or the divisor sum's reciprocal-divisor expansion gives the periodic approximations.

**The divisor count.** Write each positive integer as `n = ab`, with powerful part `a` and squarefree cofactor `b` coprime to `a`. On the level `ω(b) = k` the shift is `τ(a) 2^k`, so hits come from a translated short window among the cofactors. A nonnegative Fourier majorant controls the level counts. A Chinese remainder theorem second moment handles low phase frequencies. The short exponential-sum bound of Matomäki, Radziwiłł and Tao, in its [corrected version, arXiv:1503.05121v3](https://arxiv.org/abs/1503.05121v3), handles high phase frequencies, through OpenAI's Lean formalization in `vendor/OAI/`. On each dyadic block `[X, 2X)`, the width `⌊(log X)^(1/4)⌋` then gives a fixed bound on hits per unit of width outside a set of real starts of measure `o(X)`. This bound and the normal order of `ω` defeat the criterion for `τ`. Section 11 of the blueprint gives the details.

## Literature and scope

In two 1997 articles, [*Problems in number theory*](https://web.archive.org/web/20231014012811id_/https://www.thebookshelf.auckland.ac.nz/docs/NZJMaths/nzjmaths026/nzjmaths026-02-001.pdf#page=1) (New Zealand J. Math. 26, pp. 155–156) and [*Some of my favourite unsolved problems*](https://dl.ndl.go.jp/pid/10996926) (Math. Japon. 46, p. 533), Erdős reported joint work with Carl Pomerance and András Sárközy on unbounded exact fibers of `n + τ(n)` and `n + ω(n)`. He also reported the existence of intervals whose widths grow faster than the stated normal-order scale and whose normalized hit counts tend to infinity. Erdős expected failure for `φ` and `σ`. The catalog notes that the New Zealand article considers only functions growing slower than `(log n)^(1−c)` for some `c > 0`, which excludes `φ` and `σ`. [Bloom's comment of March 27, 2026](https://www.erdosproblems.com/forum/thread/122#post-5061) discusses these accounts. In it Bloom, agreeing with Woett, confirmed the ratio `F/f`, and noted that the New Zealand article has the width grow faster than the normal order of `f`, a direction the corrected ratio reverses. A [comment of July 24, 2026](https://www.erdosproblems.com/forum/thread/122#post-8063) in the same thread observed that, with integer starts, the width `1/x` makes the catalog's statement trivial. Requiring `F(x) → ∞` excludes such widths.

We found no proof of either reported `τ` assertion in the published series ([Part I, p. 320](https://math.dartmouth.edu/~carlp/PDF/49.pdf#page=2), [Part IV, p. 228](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf#page=2)). The growing-width theorem here supplies one diverging width with `F(u)/τ(u) → 0` on a set of natural density one and bounded normalized counts. This is compatible with the existence of Erdős's reported intervals.

[Erdős (1979)](https://www.renyi.hu/~p_erdos/1979-23.pdf) studied barriers and asked about exact multiplicities of shifted values. Erdős, Sárközy and Pomerance ([1985, Part I](https://math.dartmouth.edu/~carlp/PDF/49.pdf), Theorem 1 and its corollary) proved infinitely many exact collisions for shifts including `ω`, `Ω` and `τ`, and observed that nondecreasing integer shifts give no collisions (p. 322). The monotone non-clustering theorem here follows from the same spacing.

Erdős, Pomerance and Sárközy ([1987, Part III](https://combinatorica.hu/~p_erdos/1987-15.pdf), Theorem 3.2 and its remark) showed that the boundary count `#{m ≤ t : m + ω(m) > t}` has normal order `log log t`, with deviations of order `√(log log t)` outside sets of arbitrarily small upper density. Taking differences of cumulative shifted counts and enlarging widths at exceptional starts also yields the negative `ω` conclusion. Their [1997 Part IV](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf), Theorem 1, gives a value at most `X` with more than `c √(log X) / log log X` preimages under `n ↦ n + ω(n)` for every sufficiently large `X`, and its proof sends a positive fraction of an input block into one short interval. These are exact-fiber and single-width results.

The prime-factor variance estimates follow the second-moment tradition of [Turán (1934)](https://academic.oup.com/jlms/article-abstract/s1-9/4/274/891014). Part IV, Lemma 1 and its remark for completely additive functions ([p. 230](https://math.dartmouth.edu/~carlp/PDF/paper112.pdf#page=4)), supply such an estimate for `Ω` at modulus one. The Lean proof establishes its own variance bound and extends Plasma AI's October `ω` method to `Ω`.

[Schoenberg (1928)](https://link.springer.com/article/10.1007/BF01181156) proved the continuous distribution law of `φ(n)/n`, and Davenport, Behrend and Chowla (1933–34) established the corresponding law of `σ(n)/n`, as credited by [Erdős (1974)](https://www.renyi.hu/~p_erdos/1974-19.pdf). [Dressler (1970, §1)](https://msp.org/pjm/1970/34-2/pjm-v34-n2-p09-p.pdf) gave an elementary asymptotic for the unshifted totient count by truncating the prime product and counting residue classes, and records Erdős's linear asymptotic for the unshifted divisor-sum count. The results here use periodic approximation to estimate the shifted counts and construct admissible widths.

[Goudout's Proposition 3(9)](https://arxiv.org/pdf/1603.05809v2#page=3) (arXiv:1603.05809v2) gives a shorter prose route to the divisor-count result. Its integrated short-interval estimate on the full Fourier circle controls the exact prime-factor levels directly.

To our knowledge, the fixed-parameter density criterion for the growing-width, natural-density-one version of Erdős Problem 122 is new. The "to our knowledge" novelty claim reflects a targeted search on November 25, 2026 of Bloom's entry, discussion thread and proof-claims tab, erdosproblems.ai, arXiv listings and indexed full text, scholarly web searches and citations to Goudout's local-law papers, MathOverflow, the public Lean Zulip archive, and GitHub repositories and code including Formal Conjectures. The diagonal step uses a standard property of sets of asymptotic density zero, stated for example by [Raghavan (2017)](https://arxiv.org/abs/1712.03308). Patrick White and Claude's [working report of July 25, 2026](https://erdosproblemaday.com/day/122-repeated-values-arithmetic-functions) on Erdős Problem a Day claims unbounded exact fibers of `n + τ(n)`, with a quantitative estimate conditional on a progression estimate it leaves unverified. The report leaves the growing-width question open.

On January 26, 2026, Robb Walters's [Lean Genius statement](https://github.com/rjwalters/lean-genius/pull/1122) used the earlier ratio `f(n)/F(n)` with natural-number widths and assumed the `τ` and `ω` cases as axioms. On September 28, 2026, AItoBit proposed the growing-width and single-density-one-set conditions in an open [Formal Conjectures pull request](https://github.com/google-deepmind/formal-conjectures/pull/6654). This is the earliest public statement of these conditions for the problem that we know of. The erdosproblems.ai statement first appeared on October 8, 2026. The pull request uses natural-valued `f` and real widths on integer starts, and its classification and arithmetic variants have proof holes. Its definitions differ from these even for `f = 0`, which fails there through Lean's `F(n)/0 = 0` and clusters vacuously here because no width is admissible.

## Publication layout

`Challenge.lean` states the results using only Mathlib imports. Its eight `sorry` proofs are deliberate: this file contains the statements to audit.

- `DensityZero S` says that the counts of `S` in the initial segments `[0, n)` are eventually at most `n / k` for every positive `k`.
- `hits f x h` counts the indices `n ≥ 1` with `x < n + f(n) < x + h`. It searches only indices up to `⌈x + h⌉₊`, which contain every hit when `f` is nonnegative. The value `f 0` has no effect on the count.
- `Admissible f F`, `Clustering f`, `obstructions f C L m` and `Criterion f` are the notions of the theorem above. Bounds on normalized counts are stated by multiplying by the width, without division. `Clustering` is defined for every real-valued `f`; for `ω`, with `ω(1) = 0`, the ratio is taken on a tail where `ω` is positive.

The eight theorems are:

- `width_classification`, the criterion, `Clustering f ↔ Criterion f` for `f` nonnegative at the positive integers (the proof does not use this hypothesis, which only makes the truncated count in `hits` equal to the full count);
- `omega_not_clustering` and `big_omega_not_clustering`, for `ω` (`n.primeFactors.card`) and `Ω` (`ArithmeticFunction.cardFactors`);
- `totient_not_clustering` and `sigma_not_clustering`, for `φ` (`Nat.totient`) and `σ` (`ArithmeticFunction.sigma 1`);
- `tau_not_clustering`, for `τ` (`n.divisors.card`);
- `exists_clustering_below` and `monotone_not_clustering`, the slowly growing clustering functions and the failure for nondecreasing integer-valued functions.

`Solution.lean` imports the proof development and supplies the eight theorems. `comparator.json` selects their names and the allowed axioms for [Comparator](https://github.com/leanprover/comparator).

The proof development lives under `Erdos122/`:

- `Statement.lean` repeats the definitions of `Challenge.lean` and defines integer counterexamples (`BadWidth`).
- `Counts.lean` proves the bounds on hit counts used throughout.
- `Rounding.lean` and `Extension.lean` show that clustering fails exactly when an integer counterexample exists.
- `Necessity.lean` shows that an integer counterexample defeats the criterion. `Diagonal.lean` builds the diagonal exceptional set, and `Selection.lean` uses it to build an integer counterexample when the criterion fails.
- `Classification.lean` proves the criterion from these reductions.
- `Growth.lean` constructs the slowly growing clustering functions and proves the monotone non-clustering result.
- `OmegaMoments.lean` and `BigOmegaMoments.lean` prove the variance bounds. `OmegaEstimates.lean` proves the prime reciprocal sum and width estimates. `OmegaCounts.lean` bounds the exceptional starts and the local counts. `Omega.lean` assembles the admissible widths and proves their real-tail bounds.
- `RatioApprox.lean` defines the normalized-shift hypotheses and the cumulative count. `PeriodicApprox.lean` proves convergence of the normalized cumulative counts, and `LinearCounts.lean` combines this convergence with the small-ratio bound to defeat the criterion.
- `DivisorAverages.lean` bounds the mean contributions from divisors. `TotientApprox.lean` and `SigmaApprox.lean` verify the normalized-shift hypotheses.
- `Tau/` proves the phase estimates, Fourier majorant, divisor window bound and the reduction to the criterion. `Tau.lean` combines them.
- `Analytic/` contains Plasma AI's independently written proofs of the disk log-derivative estimates and the zeta bounds for the MRT port. They replace OpenAI's import of [StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69), which has no license, and keep the names and statements of the StrongPNT declarations that OpenAI's code uses. It proves a classical zero-free region and applies the vendored contour theorem to obtain the prime number theorem with error `O(x exp(-c √log x))` for some `c > 0`. It is under the project's Apache-2.0 license.
- `FinalAssembly.lean` assembles the arithmetic results and the slow-growth constructions.

Two vendored libraries live under `vendor/`, each under its own directory with its upstream license and a provenance README:

- `vendor/OAI/` holds the import closure of `OAI.NumberTheory.TwoPoint.ShortIntervals.MRTInputsTheorem`, 792 modules of OpenAI's Lean formalization of the corrected MRT estimates from [openai/math](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6) at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, under their upstream module names, ported to Lean v4.36.0. As recorded upstream, an internal OpenAI model wrote them.
- `vendor/PrimeNumberTheoremAnd/` holds 13 modules from OpenAI's compatibility patch against [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0) at commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, and `MediumPNT.lean`, ported from [its upstream source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/MediumPNT.lean) at the same revision, which supplies the conditional contour theorem `GenStrengthPNT`. All 14 modules are ported to Lean v4.36.0.

Each provenance README records every change.

`blueprint/proof.md` proves the eight compared theorems in prose, section by section along the Lean development.

Every Lean file, the vendored libraries included, uses the module system: its first keyword is `module`, it imports with `public import`, and it exposes its definitions with `@[expose] public section`. Seventeen files of `Erdos122/` also import modules privately with a plain `import`, and `Tau.lean`, `Tau/HighArc.lean` and `Tau/MRTInput.lean` open a plain `public section` instead. Twenty vendored OAI modules keep upstream's import of all of Mathlib, as `public import Mathlib`.

`formalization.yaml` records the mathematical sources, authorship, AI use, source fidelity, and review status for a registry submission.

`scripts/` holds the checks of the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate), unchanged: `check-lean-sources.py` checks the module headers and the 10,000-line limit, `validate-formalization.rb` checks `formalization.yaml`, and `verify-comparator.sh` runs the toolchain's `lake comparator` with its bundled NanoDa and con-ron kernels (it needs Linux and `bwrap`). Palomar registers only NanoDa with `lake comparator` and replays con-ron afterwards as a separate, advisory check.

The Lean and Mathlib versions are fixed by `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The full build includes `Challenge` and therefore reports its intentional `sorry` warnings. The proofs in `Solution` can also be built directly with `lake build Solution`.

## Citation

```bibtex
@misc{PlasmaAI:erdos-122,
  author = {{Plasma AI}},
  title = {{Erdős Problem 122: a density criterion for growing interval widths}},
  howpublished = {\url{https://github.com/plasma-ai/erdos-122}},
  year = {2026}
}
```
