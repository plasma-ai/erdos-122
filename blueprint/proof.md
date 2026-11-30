# Blueprint: a density criterion for growing interval widths

This document proves, in prose, the eight theorems that Comparator checks,
following the Lean development module by module. Each section names the
modules and the Lean declarations it describes. §§1–4 prove
`width_classification`. §§5–8 prove `omega_not_clustering`,
`big_omega_not_clustering`, `exists_clustering_below`, and
`monotone_not_clustering`, respectively. §§9–10 use periodic approximation
to prove `totient_not_clustering` and `sigma_not_clustering`. §11 proves
`tau_not_clustering`. Together these results give a density criterion for
the growing-width version of Erdős Problem 122
[stated on Plasma AI's wiki](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0122)
and show that ω, Ω, φ, σ₁ and τ fail to cluster. The arguments are Plasma
AI's, apart from the cited inputs. Plasma AI found the proofs and wrote the
Lean formalization and this document with AI agents. `formalization.yaml`
records the models and tools used in each phase. The Lean development is
the proof of record.

**Conventions.** The criterion assumes that `f` is nonnegative at every
positive integer. The value `f(0)` plays no role. Starts `x` and widths `h`
are real. For integers,
`[0, N)` is the set `{0, 1, …, N − 1}`, and a
set `S` of natural numbers has *density zero* if for every `k` there is `T`
with `k |S ∩ [0, N)| ≤ N` for every `N ≥ T` (`DensityZero`). Its *upper
natural density* is positive exactly when it does not have density zero.

---

## 1. The statement

`Statement.lean`, `Counts.lean`.

For a real start `x` and width `h`, let `Q(x, h)` count the positive integers
`n` with `x < n + f(n) < x + h` (`hits`). Distinct inputs count separately, even
if they give the same value. Since `n ≤ n + f(n) < x + h`, every hit is
among the finitely many inputs up to `⌈x + h⌉₊` (`mem_hit_indices_iff`). Two
facts about `Q` are used throughout.

- An integer start `u` and integer width `w` give `Q(u, w) ≤ u + w`, since
  every hit is a positive index at most `u + w` (`hits_int_le`).
- If `(x, x + h) ⊆ (y, y + k)`, then `Q(x, h) ≤ Q(y, k)`
  (`hits_mono_interval`).

A width function `F` is *admissible* (`Admissible`) if it is positive at
positive starts, `F(x) → ∞` as real `x → ∞`, and there is a set `S` of density
zero such that each positive integer `m` satisfies `m F(u) ≤ f(u)` for all
sufficiently large integers `u ∉ S`. The same `S` serves for every `m`. The
case `m = 1` gives `f(u) > 0` on that tail, and the inequalities express
`F(u)/f(u) → 0` there. Say that `f` *clusters* (`Clustering`) if,
for every admissible `F`, the ratio `Q(x, F(x))/F(x)` is unbounded on every
tail of real starts.

For integers `C ≥ 2` and `L, m ≥ 1`, let `E(C, L, m)` (`obstructions`) be the
set of integer starts `u` at which **every** integer width `L ≤ w ≤ f(u)/m`
satisfies `Q(u, w) > C w`. If the range contains no integer width, `u` belongs
to `E(C, L, m)`.

**Theorem** (`width_classification`). The function `f` clusters if and only if
for every `C ≥ 2` there are `L, m ≥ 1` such that `E(C, L, m)` has positive
upper natural density (`Criterion`).

The criterion makes sense even when no admissible width exists. In that case
clustering holds vacuously.

Both sides are compared with a third condition. An *integer counterexample*
(`BadWidth`) consists of a constant `C ≥ 2` and integer widths `w(u)` growing
to infinity with `u`, such that `w(u)/f(u) → 0` off a set of density zero and
`Q(u, w(u)) ≤ C w(u)` for every sufficiently large integer `u`, including
those in the exceptional set. §2 shows that clustering fails exactly when an
integer counterexample exists, and §3 shows the same for the criterion.

---

## 2. Reducing real starts to integer starts

`Rounding.lean`, `Extension.lean`.

**Rounding** (`badWidth_of_not_clustering`). If clustering fails, some
admissible `F` and integer `B ≥ 0` satisfy `Q(x, F(x)) ≤ B F(x)` for all
sufficiently large real `x`. At integer starts take `w(u) = ⌊F(u)⌋`. These
widths still grow and satisfy the ratio condition on the same set. Eventually
`w(u) ≥ 1` and `w(u) ≤ F(u) < w(u) + 1 ≤ 2 w(u)`. The smaller interval has at
most as many hits, so `C = 2B + 2` works.

**Extension** (`not_clustering_of_badWidth`). Conversely, given an integer
counterexample, set `u = ⌊x⌋` and `F(x) = max(1, w(u) − 1)`. This is positive,
grows to infinity, and eventually satisfies `F(u) ≤ w(u)` at integer starts.
Once `w(u) ≥ 2`, the interval `(x, x + F(x))` lies inside `(u, u + w(u))`,
since `u ≤ x < u + 1`. Thus its count is at most `C w(u) ≤ 2C F(x)` on a whole
real tail, and clustering fails.

---

## 3. When an integer counterexample exists

`Necessity.lean`, `Diagonal.lean`, `Selection.lean`.

**Necessity** (`not_criterion_of_badWidth`). Suppose first that `w` is an
integer counterexample with constant `C` and exceptional set `S`. Fix
`L, m ≥ 1`. At all sufficiently large `u ∉ S`, the width `w(u)` lies between
`L` and `f(u)/m` and has at most `C w(u)` hits. Hence `E(C, L, m)` is contained
in `S` together with a finite initial segment, so it has density zero. This
one `C` defeats the criterion for every `L, m`.

**The diagonal set** (`densityZero_diagonal`). Conversely, suppose the
criterion fails for `C ≥ 2`. Every `E(C, L, m)` then has density zero. Write
`E_j = E(C, j + 1, j + 1)` for `j ≥ 0`. These sets increase with `j` because
the range of widths to test shrinks. We need a stage `s(u)` that grows slowly
enough for the single set `S` of starts `u` with `u ∈ E_j` for `j = s(u)` to
keep density zero.

For each `j`, choose `T_j` so that `j |E_j ∩ [0, N)| ≤ N` for every integer
`N ≥ T_j`. Let `s(u)` be the largest `j ≤ u` with `T_j ≤ u`, taking zero if
none qualifies. Then `s` is nondecreasing and `s(u) ≥ k` for
`u ≥ max(k, T_k)`. For such `N`, put `j = s(N)`. Every member of `S` below `N`
lies in `E_j`, and `T_j ≤ N`. Therefore

```
k |S ∩ [0, N)| ≤ j |E_j ∩ [0, N)| ≤ N.
```

This holds eventually for each `k`, so `S` has density zero.

**Selection** (`badWidth_of_not_criterion`). Now put `j = s(u)` and choose
`w(u)` as follows.

- If `u ∉ S`, then `u ∉ E_j`. There is an integer width `w(u) ≥ j + 1` such
  that `(j + 1) w(u) ≤ f(u)` and `Q(u, w(u)) ≤ C w(u)`.
- If `u ∈ S`, take `w(u) = max(u, j + 1)`. Then
  `Q(u, w(u)) ≤ u + w(u) ≤ 2 w(u) ≤ C w(u)`.

Both choices give `w(u) ≥ s(u) + 1 → ∞`. Off `S`, the ratio `w(u)/f(u)` is at
most `1/(s(u) + 1)`, and the count bound holds everywhere. These widths form
an integer counterexample.

---

## 4. Assembly

`Classification.lean`.

By §2, clustering fails exactly when an integer counterexample exists, and by
§3 the criterion fails exactly when one exists. So clustering and the
criterion are equivalent (`width_classification_proved`), and `Solution.lean`
restates this as `width_classification`. The proof uses only the finite
count in `hits` and never uses nonnegativity, so the equivalence holds for
every real-valued `f`. Nonnegativity makes this finite count equal to the
count over all positive integers, by the argument in §1.

---

## 5. The distinct prime factor count

`OmegaMoments.lean`, `OmegaEstimates.lean`, `OmegaCounts.lean`, `Omega.lean`,
`FinalAssembly.lean`. The dyadic construction follows [Plasma AI's public
claim](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/problems/arithmetic_functions/E0122/claims/2026_10_19_plasma_ai.md).

Write `ω(n)` for the number of distinct prime factors of `n`, and `A(X)`
for the sum of `1/p` over primes `p ≤ X`. Counting multiples gives
`∑_{1 ≤ n ≤ X} ω(n) = ∑_{p ≤ X} ⌊X/p⌋ ≥ X A(X) − X`, since there are at
most `X` primes in the sum. For the second moment, equal pairs of primes
contribute at most `X A(X)`. Each ordered pair of distinct primes `p, q`
contributes `⌊X/(pq)⌋ ≤ X/(pq)`, so these pairs contribute at most
`X A(X)^2`. Expanding the square gives
`∑_{1 ≤ n ≤ X} (ω(n) − A(X))^2 ≤ 3 X A(X)` (`omega_variance`).
Mathlib supplies the divergence of the prime reciprocal series and the
harmonic estimate giving `A(X) ≤ 1 + log X` for `X ≥ 1`.

For starts in `[2^j, 2^(j+1))`, take `X = 2^(j+2)` and
`H = ⌈A(X)^(3/4)⌉`. Then `H → ∞`, `H/A(X) → 0`,
`A(X)/H^2 → 0`, and eventually `H + 1 ≤ 2^(j+1)`. Call an input
`1 ≤ n ≤ X` deviant if `|ω(n) − A(X)| > H`. By the variance bound there
are `o(2^j)` deviant inputs. A start is exceptional if its window
`(u, u + H + 1)` contains more than `H + 1` shifted values from these
inputs, counted with multiplicity. Each deviant input contributes to at
most `H` such windows, so the number of exceptional starts is at most the
number of deviant inputs. The union of the exceptional starts and the
deviant inputs restricted to their own dyadic blocks has natural density
zero. For each fixed accuracy the small per-block bounds sum geometrically,
and a partial last block contributes at most its full bound.

In a sufficiently large block, an ordinary integer start satisfies
`u + H + 1 ≤ X`. All its hits therefore have `n ≤ X` since `ω(n) ≥ 0`.
Put `a = ⌊A(X)⌋`. A hit from a nondeviant input has
`u + 1 − a − H ≤ n ≤ u + 2H − a`, so there are at most `3H` such
inputs. Including the deviant inputs gives at most `4H + 1 ≤ 7H` hits
once `H ≥ 1`.

At a real start `x`, use the block of `u = ⌊x⌋` and put `F(x) = max(1, H)`.
At exceptional starts additionally take the maximum with `2(u + 1)`.
Every such width is positive and grows to infinity. The real window lies
inside `(u, u + F(x) + 1)`. At ordinary starts use the bound `7H`.
At exceptional starts the number of hits is at most `u + F(x) + 1 ≤ 2F(x)`.
Outside the density-zero union, at large integer starts `F(u) = H` and
`ω(u) ≥ A(X) − H`. The ratio therefore tends to zero there. This proves
`omega_admissible_bounded` and hence `omega_not_clustering_proved`.

---

## 6. Prime factors with multiplicity

`BigOmegaMoments.lean`, `Omega.lean`, `FinalAssembly.lean`.

Let `Ω(n) = ArithmeticFunction.cardFactors n` and keep the center `A(X)`
from §5. For a positive integer `n`, let `s` be the square root of its
largest square divisor, so the exponent of each prime in `s` is half its
exponent in `n`, rounded down. For an exponent `a ≥ 1` the contribution
to `Ω(n) − ω(n)` is `a − 1 ≤ 2⌊a/2⌋`. Thus
`0 ≤ Ω(n) − ω(n) ≤ 2 Ω(s)`. Since `2^Ω(s) ≤ s`, the inequality
`log s ≤ 4 s^(1/4)` bounds the square of this difference by a constant
times `s^(1/2)`. For each `s` there are at most `X/s²` such inputs up to
`X`, because `s²` divides each of them. Summing over `s` bounds the
second moment of `Ω − ω` by a constant times `X ∑_{s ≥ 1} s^(-3/2)`.
The series converges, giving a bound by a fixed constant times `X`.

Expanding `Ω − A(X) = (ω − A(X)) + (Ω − ω)` and applying
`(a + b)² ≤ 2a² + 2b²` gives
`∑_{1 ≤ n ≤ X} (Ω(n) − A(X))² ≤ K X (A(X) + 1)` for some fixed
`K > 0` (`bigOmega_variance`). The same width `H` as in §5 satisfies
`(A(X) + 1)/H² → 0`. The dyadic exceptional-width argument uses this
variance estimate and the integrality and nonnegativity of the shift.
It gives `bigOmega_admissible_bounded` and
`big_omega_not_clustering_proved`.

---

## 7. Slowly growing clustering functions

`Growth.lean`, `FinalAssembly.lean`.

Let `B` be nondecreasing and tend to infinity. Choose successive stages
`[N_j, N_{j+1})` with `B(n) ≥ 2(j + 1)²` for `n ≥ N_j`. Set
`b_j = 2(j + 1)` and `r_j = 1 + (Nat.unpair j).2`. Then
`1 ≤ r_j ≤ j + 1`, and each fixed positive `r` occurs at arbitrarily
large stages. Choose `N_{j+1}` at the end of `q_j ≥ N_j + 1` whole
blocks of length `(r_j + 1)b_j`, far enough to meet the threshold for
the next stage.

In each block, number its subintervals of length `b_j` from `0` to
`r_j`. In subinterval `t < r_j`, set `f(n) = (r_j − t)b_j`, so its
shifted values land in subinterval `r_j`. In subinterval `r_j`, set
`f(n) = b_j`. Before the first stage set `f(n) = 2`. On each stage
`b_j ≤ f(n) ≤ r_j b_j ≤ 2(j + 1)²`, so `f` tends to infinity and
eventually lies below `B`.

Fix `C ≥ 2` and take stages with `r_j = 2C + 1`. At each start `u` in
the first half of a target subinterval, every integer width
`2 ≤ w ≤ f(u)/2 = b_j/2` keeps all `w − 1` interior integers in that
target. Each has at least `r_j` preimages, giving
`r_j(w − 1) > C w`. Such starts belong to `E(C, 2, 2)`. There are
`q_j (j + 1)` of them below `N_{j+1}`, and
`N_{j+1} ≤ q_j (j + 1)(2(r_j + 1) + 1)`. The obstruction set
therefore has positive upper natural density
(`exists_criterion_below`). The criterion gives the clustering witness
(`exists_clustering_below_proved`).

---

## 8. Nondecreasing integer-valued shifts

`Growth.lean`, `FinalAssembly.lean`.

Let `f` be nondecreasing, positive at positive integers, and tend to infinity,
with integer values. The map `n ↦ n + f(n)` is strictly increasing. Hence an
integer window of width `w` has at most `w` hits. Take
`w(u) = ⌊√f(u)⌋`, which tends to infinity. For each integer `m`,
eventually `m ≤ w(u)`, so `m w(u) ≤ w(u)² ≤ f(u)`. The exceptional set
can be empty. This gives a `BadWidth`, and §2 gives
`monotone_not_clustering_proved`. For any bound `B` as in §7,
`max(1, ⌊B(n)⌋)` gives a nondecreasing example that diverges and lies
below `B` eventually.

---

## 9. A sufficient condition using periodic approximation

`RatioApprox.lean`, `PeriodicApprox.lean`, `LinearCounts.lean`,
`FinalAssembly.lean`. The sufficient condition is Plasma AI's.

Let `f(n) ≥ 0` at the positive integers and let `z(n) = f(n)/n`. Assume
that, for every `ε > 0`, there is a nonnegative periodic function `g`
such that `∑_{1 ≤ n ≤ N} |z(n) − g(n)| ≤ εN` for all `N`
(`PeriodicApprox`). Also assume that for every `η > 0` there is a
`δ > 0` such that `#{1 ≤ n ≤ N : z(n) < δ} ≤ ηN` for all sufficiently
large `N` (`SmallRatioTail`).

**Cumulative counts** (`cumulative_converges`). Write `A_f(N)` for the
number of positive indices with `n + f(n) ≤ N`. Every such index is at
most `N`. If `g` has positive period `P`, define `A_g*(x)` by counting
positive `n` with `n(1 + g(n)) ≤ x`. In residue class `r` modulo `P`,
this counts the positive elements of the class up to `x/(1 + g(r))`.
The count differs from `x/(P(1 + g(r)))` by at most three, allowing for
the floors and endpoints. Summing over residues gives
`|A_g*(x) − κ_g x| ≤ 3P` for `x ≥ 0`, where
`κ_g = (1/P) ∑_{r < P} 1/(1 + g(r))` lies in `[0, 1]`.

Fix `0 < a ≤ 1` and choose the approximation with `ε = a²`. At most
`aN` indices up to `N` have `|z(n) − g(n)| > a`. On the other
indices the shifted values differ by at most `aN`. Hence
`A_g*((1 − a)N) − aN ≤ A_f(N) ≤ A_g*((1 + a)N) + aN`. The lower
comparison uses only indices up to `N` because `g ≥ 0`. The periodic
count estimate gives `|A_f(N)/N − κ_g| ≤ 2a + 3P/N` for positive
`N`. For any prescribed accuracy, choose `a` first and then let
`N` grow with the corresponding period fixed. The ratios `A_f(N)/N`
are Cauchy and converge to some `κ ≤ 1`.

**From cumulative counts to widths** (`not_clustering_of_cumulative_limit`).
Fix the obstruction parameters `L, m ≥ 1` and a threshold `δ > 0`.
Set `b = min(1, δ/(2(m + 1)))` and `w(u) = ⌈bu⌉`. Eventually
`w(u) ≥ L` and `m w(u) ≤ δu`. A hit at integer start `u` is counted
by `A_f(u+w(u))` and excluded from `A_f(u)`. On a tail the cumulative
error is at most `(b/4)v` at each argument `v`, so

```
Q(u, w(u)) ≤ κ w(u) + (b/4)(2u + w(u)) ≤ 2 w(u).
```

The last inequality uses `bu ≤ w(u)`, `b ≤ 1`, and `κ ≤ 1`.
At any sufficiently large start with `f(u) ≥ δu`, this width defeats
the obstruction for `C = 2`. The small-ratio hypothesis makes the
remaining proportion arbitrarily small, and the finite initial segment
has density zero. Thus every `E(2, L, m)` has density zero. Applying
the selection and extension steps of §§2–3 gives
`not_clustering_of_periodicApprox`.

---

## 10. Euler's totient and the divisor sum

`DivisorAverages.lean`, `TotientApprox.lean`, `SigmaApprox.lean`,
`FinalAssembly.lean`.

**Mean bounds for divisors.** For nonnegative weights `w(d)`, count the
contribution of `d` to all `1 ≤ n ≤ N` by counting its multiples.
Their number is `⌊N/d⌋` for `d > 0`. The sum of the weights over
multiples is therefore at most `N ∑_d w(d)/d`. For weights `1/d`
supported on `d > K ≥ 1`, the mean is at most `1/K`, using the
telescoping bound `1/d² ≤ 1/(d − 1) − 1/d`.

**Euler's totient** (`totient_not_clustering_proved`). For each positive
`n`, Euler's product gives `φ(n)/n = ∏_{p ∣ n} (1 − 1/p)`.
Retain the factors at primes `p ≤ K`. Their product as a function of
`n` is periodic with period the product of those primes, and the
pointwise error is at most the sum of `1/p` over the omitted prime
divisors. The mean bound for divisors makes this error at most `1/K`
on average. Also, `−log(1 − 1/p) ≤ 1/(p − 1) ≤ 2/p`, so the sum of
`−log(φ(n)/n)` up to `N` is at most `2N`. At a ratio below
`exp(−2/η)` the negative logarithm exceeds `2/η`. The number of
such ratios is at most `ηN`.

**Sum of positive divisors** (`sigma_not_clustering_proved`). Replacing
each divisor `d` by its complementary divisor `n/d` gives
`σ₁(n)/n = ∑_{d ∣ n} 1/d` for positive `n`. The sum over
`d ≤ K` is periodic with period `K!`. The mean bound for divisors
again gives mean error at most `1/K`. The term at `d = 1` ensures
that every ratio is at least one.

These results apply the same growing-width formulation to the real casts
of `Nat.totient` and `ArithmeticFunction.sigma 1`. The admissible widths
give bounded normalized counts on a real tail for each function.

---

## 11. The divisor count

Write $Q(x,h)$ for hits with the shift $f(n)=\tau(n)$, where $\tau(n)$
counts positive divisors. Set $h=\lfloor(\log X)^{1/4}\rfloor$ and
$\ell_X=\log\log X$. The window bound asks for one integer $C\ge2$
such that

$$
\big|\{x\in[X,2X):Q(x,h)>Ch\}\big|=o(X)
\qquad (X=2^j\to\infty).
$$

Here $|\cdot|$ is Lebesgue measure. For $u=\lfloor x\rfloor$ the
integer shifted values in $(x,x+h)$ lie in $(u,u+h]$. All the
contributing inputs have $n\le3X$ for large $X$, so it suffices to
bound the number of integer starts whose half-open windows exceed $Ch$.
`Tau/WindowBound.lean`, `Tau/Reduction.lean`.

### 11.1. Translated cofactor windows and the Fourier majorant

Every positive integer factors uniquely as $n=ab$, where $a$ is powerful
(each prime exponent is at least two), $b$ is squarefree and $\gcd(a,b)=1$.
Then $\tau(n)=\tau(a)2^{\omega(b)}$. Fix $A$ and retain $a\le A$ and levels
$k=\omega(b)$ in the band $|k-\ell_X|\le \ell_X^{3/4}$, with its endpoints
rounded out by at most one. Put $d=\tau(a)2^k$. A retained hit in an
integer window $(u,u+h]$ gives a cofactor in $(v,v+H]$, with
$v=\lfloor(u-d)/a\rfloor$, $Y=\lfloor X/a\rfloor$ and
$H=\lfloor h/a\rfloor+1$. For fixed $A$, all retained shifts are
$O_A((\log X)^2)$. Discarding $O_A((\log X)^2)$ starts at the block
endpoints puts every such $v$ in $[Y,2Y)$. Each $v$ comes from at most
$a$ starts for fixed $a,k$. Dropping the squarefree and coprimality
restrictions gives an upper bound by the count at level $k$.
`Tau/PowerfulPart.lean`, `Tau/WindowBound.lean`.

Fix $\delta=1/4$. The triangular function
$K_\delta(\theta)=(1-|\theta|/\delta)/\delta$ on $[-\delta,\delta]$
has integral one. Its Fourier integral $W(j)$ has $W(0)=1$ and
$W(j)=2(1-\cos(j\delta))/(j\delta)^2$ for $j\ne0$. Thus
$1_{\{j=0\}}\le W(j)\le1$ and $M=\sum_{j\in\mathbb Z}W(j)<\infty$.
Use $W(\omega(b)-k)$ to majorize the level indicator.

Write $f_\theta(n)=\exp(i\theta\omega(n))$, let $S_\theta(v)$ be its
mean over $v+1,\ldots,v+H$, and let $\mu_\theta$ be its mean over
$Y,\ldots,2Y-1$. Denote the normalized integral of the discrepancy by

$$
E(Y,H)=\int_{-\delta}^{\delta}\frac{1}{Y}
  \sum_{Y\le v<2Y}|S_\theta(v)-\mu_\theta|\,d\theta.
$$

By Fourier integration, each class's short majorant mean exceeds its
empirical dyadic mean by at most
$\delta^{-1}\int_{-\delta}^{\delta}|S_\theta(v)-\mu_\theta|\,d\theta$.
The empirical means sum to at most $M$ over any finite set of levels,
since the sum over all integer levels is $M$ at each input.
`Tau/FourierMajorant.lean`, `Tau/WindowPhaseBasic.lean`.

### 11.2. The low arc

Put $\ell=\log\log Y$, $R=\lceil\ell\rceil$,
$Z=\lfloor Y^{1/(100R)}\rfloor$ and $z=e^{i\theta}$. For
$|\theta|\le\ell^{-7/16}$ and $(\log Y)^{1/8}\le H\le Y$, truncate
$f_\theta(v+j)$ to the product of $z^{1_{p\mid v+j}}$ over $p\le Z$.
In the model with independent uniform residues modulo the primes,
the mean at a single offset is
$\mu_Z=\prod_{p\le Z}(1+(z-1)/p)$.

For a pair of offsets $j,k$, multiply the factor for $v+j$ by the
complex conjugate of the factor for $v+k$ at each prime. If
$j\equiv k\pmod p$, this product is one. Otherwise $p$ divides at
most one of $v+j$ and $v+k$, so the two weighted residue indicators
have disjoint support. The Chinese remainder theorem gives
discrepancy at most $1/Y$ for each joint residue pattern on distinct
primes. Expand the product
through degree $R-1$ and control the Taylor remainder by the sum
of absolute degree-$R$ products. This bound follows because each
factor on the line segment used for Taylor expansion has modulus
at most one. With $K=2|z-1|\le 2|\theta|$, the comparison through
degree $R$ gives an error in each single or pair expectation bounded by

$$
\frac{(R+1)\max(1,\pi(Z))^R}{Y}
  +2K^R\prod_{p\le Z}(1+1/p),
$$

where $\pi(Z)$ counts primes up to $Z$. The first term is
$O(RY^{-99/100})$. The second is smaller than any fixed inverse
power of $\ell$ by Mertens's bound and the factor $K^R$.

At a prime the model pair mean differs from the product of marginals
by $|z-1|^2(1_{\{j\equiv k\bmod p\}}/p-1/p^2)$. Telescope the products
of these factors, whose moduli are at most one. For each $j$ at most
$H/p+1$ offsets $k$ agree modulo $p$, including the diagonal. Averaging
over pairs bounds the model second moment about $\mu_Z$ by
$|z-1|^2\sum_{p\le Z}(2/p^2+1/(pH))=O(|\theta|^2)$. Adding the CRT
errors and taking a square root gives the truncated mean absolute
discrepancy. The omitted primes change the mean by at most
$|\theta|\big(3+\sum_{Z<p\le3Y}1/p\big)=O(|\theta|\log\ell)$.
Consequently the mean absolute deviation from $\mu_Z$ is
$O(\ell^{-3/8})$, using $\log\ell\le\ell^{1/16}$ eventually.
`Tau/LowArc.lean`, `Tau/LowArcScale.lean`.

### 11.3. The high arc and the integrated estimate

Use the squared pretentious distance
$D_N^2(f,g)=\sum_{p\le N}(1-\Re(f(p)\overline{g(p)}))/p$.
Equation (1.12) of corrected Matomäki–Radziwiłł–Tao, with $H=V$ in
the modulus cutoff of their Theorem 1.7, gives the Liouville-distance
bound $D_V^2(\lambda,\chi n^{it})\ge(\tfrac13-\varepsilon)\log\log V
+O_\varepsilon(1)$ uniformly for $q\le(\log V)^{1/125}$ and $|t|\le V$.
The argument below needs only the weaker bound
$D_V^2(\lambda,\chi n^{it})\ge\tfrac{1}{10}\log\log V-O(1)$ in the same
range, which Lean derives from the vendored Hurwitz-growth theorem.
[Corrected MRT, equation (1.12)](https://arxiv.org/pdf/1503.05121v3#page=6),
`Tau/HighArc.lean`.

Set $N=2Y$. For $4/N\le|\theta|\le1/4$ choose
$r=\lfloor\pi/|\theta|\rfloor$. Then $r\le N$ and
$|e^{ir\theta}+1|\le|\theta|$. Take a character modulo
$q\le\min((\log N)^{1/125},(\log H)^5)$ and a height $|t|\le N$.
At primes write
$u=e^{i\theta}$ and $v=\chi(p)p^{it}$. The bound
$|u^r-v^r|\le r|u-v|$ on the unit circle gives

$$
1+\Re(v^r)\le 2r^2(1-\Re(u\overline v))+\theta^2.
$$

The same inequality holds if $p\mid q$, when $v=0$. For the powered
twist $\chi^r n^{irt}$ the modulus still satisfies
$q\le(\log(N^2))^{1/125}$ and $|rt|\le N^2$. Apply the Liouville input
at $V=N^2$. Removing primes above $N$ costs $O(1)$ by Mertens,
and the $\theta^2$ term costs at most
$\frac1{16}\log\log N+O(1)$. Since $r\le4/|\theta|$, we obtain
$D_N^2(f_\theta,\chi n^{it})\ge c\theta^2\log\log N$ for a fixed
$c>0$, uniformly in the permitted twists.
`Tau/HighArc.lean`, `Tau/Mertens.lean`.

The phase $f_\theta$ is multiplicative and has modulus one.
Apply corrected MRT Theorem 1.7 at additive frequency zero
with $10\le H\le N$. The short sum for real starts is constant
on each unit cell, so restricting the start integral to $[Y,2Y)$
and dividing by $HY$ bounds the mean of $|S_\theta|$ by a constant
times

$$
e^{-c\theta^2\log\log N/20}
  +\frac{\log\log H}{\log H}+(\log N)^{-1/700}.
$$

For the cofactor scales above, $\log H\sim\ell/4$. Take
$\theta_0=B\sqrt{\log\ell/\ell}$ with $B$ large enough that
the exponential is $O(\ell^{-1})$ on $\theta_0\le|\theta|\le\delta$.
There the mean of $|S_\theta|$ is $O(\log\ell/\ell)$.
[Corrected MRT, Theorem 1.7](https://arxiv.org/pdf/1503.05121v3#page=6),
`Tau/MRTInput.lean`,
[OpenAI theorem source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/TwoPoint/ShortIntervals/MRTInputsTheorem.lean).

The Lean port supplies the analytic support for MRT in `Erdos122/Analytic/`.
The independently written proofs use Mathlib's disk estimates and the
vendored zeta bounds to prove a classical zero-free region of width
proportional to $1/\log(|t|+2)$ and a bound of order $\log^2(|t|+2)$ for the
zeta logarithmic derivative in a narrower region. The conditional contour
theorem `GenStrengthPNT` then gives
$\psi(x)=x+O(x\exp(-c\sqrt{\log x}))$ for some $c>0$.
That theorem is ported from `PrimeNumberTheoremAnd/MediumPNT.lean` at
upstream revision `c39a751132c88b6e8080b74c74023fd95b3d8be0` under Apache-2.0.
`Analytic/`, `vendor/PrimeNumberTheoremAnd/README.md`.

For any 1-bounded sequence, the start average of its short means
differs from its dyadic empirical mean by at most $2H/Y$, by shifting
the sampling interval for each offset. Centering at the empirical
mean therefore costs at most twice the deviation from $\mu_Z$ on
the low arc, or twice the mean of $|S_\theta|$ on the high arc,
plus $2H/Y$. Since $\theta_0=O(\ell^{-7/16})$, the low arc
contributes $O(\ell^{-13/16})$. The high arc has bounded length and
contributes $O(\log\ell/\ell)$. Thus
$\ell_X^{3/4} E(Y,H)\to0$ for each fixed $a$.
`Tau/WindowPhaseEstimate.lean`.

### 11.4. The window bound and the criterion

For fixed $A$ there are $O(\ell_X^{3/4})$ retained levels and each
translated cofactor start has at most $a$ preimages. The summed
majorant error over all retained groups has normalized start mean
$o_A(1)$ by the integrated estimate. The empirical contribution
to hits divided by $h$ is at most
$M\sum_{a\le A,\ a\ \mathrm{powerful}}(1/a+1/h)$ because
$H/h\le1/a+1/h$. Writing each powerful $a$ as $s^2t^3$ with
squarefree $t$ gives $\sum_{a\ \mathrm{powerful}}1/a\le\zeta(2)\zeta(3)\le3$.
Hence the retained normalized count is at most $3M+o_A(1)$ plus
a nonnegative error with normalized start mean $o_A(1)$.

The variance bound of §5 and Mertens's estimate give
$\sum_{n\le3X}(\omega(n)-\ell_X)^2=O(X\ell_X)$.
Chebyshev's inequality bounds the off-band cofactors by $o_A(X)$
inputs for the finitely many $a\le A$. Counting multiples bounds
the inputs with $a>A$ by
$3X\sum_{a>A,\ a\ \mathrm{powerful}}1/a$. Each discarded input
contributes to at most $h$ half-open integer windows, so the number
of starts with more than $h+1$ discarded hits is at most the number
of discarded inputs.

Choose one integer $C>3M+3$. Markov's inequality bounds the starts
where the retained normalized error exceeds one by $o_A(X)$. Add
the discarded-hit and endpoint exceptions. The upper limit of their
combined proportion is at most $3\sum_{a>A,\ a\ \mathrm{powerful}}1/a$
for each fixed $A$. Sending $A$ to infinity proves the window bound.
`Tau/WindowBound.lean`.

Every shifted value in the open integer window $(u,u+h)$ remains
in $(x,x+h)$ throughout $u\le x<u+1$. The real-start overload
bound therefore controls the count of overloaded open integer
windows. The variance estimate also gives
$\omega(u)\ge(3/4)\ell_X$ outside $o(X)$ integer starts, where
$\tau(u)\ge2^{\omega(u)}$ makes $h/\tau(u)\to0$ uniformly.
For any fixed $L,m$, these ordinary starts have
$L\le h\le\tau(u)/m$ and at most $Ch$ hits eventually. The union of
the exceptional sets has natural density zero by summing the
dyadic counts geometrically, including the last partial block.
The obstruction sets for this $C$ therefore all have density zero.
The criterion gives $\neg\mathrm{Clustering}(\tau)$.
`Tau/DyadicBounds.lean`, `Tau.lean`.

Goudout's Proposition 3(9) supplies an alternative prose proof.
Use deviation parameter $100\log\log H/\log H$. At these cofactor
lengths the exceptional proportion is $o(\log\ell/\ell)$, and the
full-circle short-versus-empirical phase discrepancy is bounded
on exceptional starts. Its mean is therefore $O(\log\ell/\ell)$.
Fourier coefficient extraction gives that same mean error
uniformly for each exact level. The empirical level masses sum to
one, so the translated windows and discarded-input estimates give
the divisor window bound.
[Goudout, Proposition 3(9), arXiv:1603.05809v2](https://arxiv.org/pdf/1603.05809v2#page=3).
