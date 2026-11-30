module

public import Erdos122.Extension
public import Erdos122.RatioApprox
public import Erdos122.Selection
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Non-clustering from linear cumulative counts

An asymptotically linear cumulative count bounds the hits at widths of any
fixed positive fraction of the start. The fraction can be chosen small enough
to defeat each fixed-parameter obstruction away from a small-ratio set.
-/

@[expose] public section

namespace Erdos122

open Filter Finset
open scoped Topology

/-- All hits in an open integer window occur in the corresponding difference
of closed cumulative counts. -/
private theorem hits_add_cumulative_le (f : ℕ → ℝ) (u w : ℕ) :
    hits f u w + cumulative f u ≤ cumulative f (u + w) := by
  classical
  let A (v : ℕ) := (Icc 1 v).filter (fun n : ℕ => (n : ℝ) + f n ≤ (v : ℝ))
  have hsub : A u ⊆ A (u + w) := by
    intro n hn
    obtain ⟨hn, hv⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hnu⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₁, by omega⟩,
      hv.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) w])⟩
  have hcard : hits f u w ≤ (A (u + w) \ A u).card := by
    unfold hits
    rw [← Nat.cast_add, Nat.ceil_natCast]
    apply card_le_card
    intro n hn
    obtain ⟨hn, hleft, hright⟩ := mem_filter.mp hn
    exact mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hn, hright.le⟩, fun hn₀ => (not_le_of_gt hleft) (mem_filter.mp hn₀).2⟩
  change hits f u w + (A u).card ≤ (A (u + w)).card
  rw [← card_sdiff_add_card_eq_card hsub]
  exact Nat.add_le_add_right hcard _

private theorem eventually_good_width {f : ℕ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (hcount : Tendsto (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ))
    (L m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : ℕ, ∀ u ≥ U, ∃ w : ℕ, L ≤ w ∧
      (m : ℝ) * (w : ℝ) ≤ δ * (u : ℝ) ∧ hits f u w ≤ 2 * w := by
  let a := min 1 (δ / (2 * ((m : ℝ) + 1)))
  have ha : 0 < a := lt_min zero_lt_one (div_pos hδ (by positivity))
  have ha₁ : a ≤ 1 := min_le_left ..
  have ham : 2 * (m : ℝ) * a ≤ δ := by
    have h := (le_div_iff₀ (show 0 < 2 * ((m : ℝ) + 1) by positivity)).mp
      (min_le_right 1 (δ / (2 * ((m : ℝ) + 1))))
    nlinarith only [h, ha]
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp hcount) (a / 4) (by positivity)
  obtain ⟨D, hD⟩ := exists_nat_ge (((L : ℝ) + 1) / a)
  refine ⟨max 1 (max B D), fun u hu => ?_⟩
  have hu₁ : 1 ≤ u := (le_max_left ..).trans hu
  have huB : B ≤ u := (le_max_left ..).trans ((le_max_right ..).trans hu)
  have huD : D ≤ u := (le_max_right ..).trans ((le_max_right ..).trans hu)
  have hlarge : (L : ℝ) + 1 ≤ a * (u : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (hD.trans (by exact_mod_cast huD))
  let w := ⌈a * (u : ℝ)⌉₊
  have hwlow : a * (u : ℝ) ≤ (w : ℝ) := Nat.le_ceil _
  have hwupper : (w : ℝ) ≤ 2 * (a * (u : ℝ)) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ a * (u : ℝ) by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) L]
  refine ⟨w, by exact_mod_cast (show (L : ℝ) ≤ (w : ℝ) by linarith), ?_, ?_⟩
  · calc
      (m : ℝ) * (w : ℝ) ≤ (m : ℝ) * (2 * (a * (u : ℝ))) :=
        mul_le_mul_of_nonneg_left hwupper (Nat.cast_nonneg m)
      _ = (2 * (m : ℝ) * a) * (u : ℝ) := by ring
      _ ≤ δ * (u : ℝ) := mul_le_mul_of_nonneg_right ham (Nat.cast_nonneg u)
  have herror (v : ℕ) (hv₁ : 1 ≤ v) (hvB : B ≤ v) :
      |(cumulative f v : ℝ) - κ * (v : ℝ)| ≤ (a / 4) * (v : ℝ) := by
    have hv : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
    have he := (hB v hvB).le
    rw [Real.dist_eq, div_sub' hv.ne', abs_div, abs_of_pos hv] at he
    simpa only [mul_comm (v : ℝ) κ] using (div_le_iff₀ hv).mp he
  have hlo := (abs_le.mp (herror u hu₁ huB)).1
  have hhi := (abs_le.mp (herror (u + w) (by omega) (by omega))).2
  have hh : (hits f u w : ℝ) + (cumulative f u : ℝ) ≤ (cumulative f (u + w) : ℝ) := by
    exact_mod_cast hits_add_cumulative_le f u w
  have hw₀ : 0 ≤ (w : ℝ) := Nat.cast_nonneg w
  push_cast at hhi
  have hc : (hits f u w : ℝ) ≤ 2 * (w : ℝ) := by
    nlinarith only [hh, hlo, hhi, hwlow,
      mul_le_mul_of_nonneg_right hκ hw₀, mul_le_mul_of_nonneg_right ha₁ hw₀, hw₀]
  exact_mod_cast hc

private theorem densityZero_of_smallRatioTail {f : ℕ → ℝ} (htail : SmallRatioTail f)
    {S : Set ℕ} (hsub : ∀ δ : ℝ, 0 < δ → ∃ U : ℕ, ∀ u ≥ U,
      u ∈ S → f u < δ * (u : ℝ)) : DensityZero S := by
  classical
  intro k
  rcases k.eq_zero_or_pos with rfl | hk
  · exact ⟨0, by simp⟩
  let ε := (2 * (k : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, N₀, hN₀⟩ := htail ε hε
  obtain ⟨U, hU⟩ := hsub δ hδ
  let M := max 1 U
  refine ⟨max N₀ (2 * k * M), fun N hN => ?_⟩
  have hcover : (range N).filter (fun u => u ∈ S) ⊆
      range M ∪ (Icc 1 N).filter (fun n => f n < δ * (n : ℝ)) := by
    intro u hu
    obtain ⟨hur, huS⟩ := mem_filter.mp hu
    by_cases h : u < M
    · exact mem_union_left _ (mem_range.mpr h)
    · have hm := le_of_not_gt h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(le_max_left ..).trans hm, (mem_range.mp hur).le⟩,
        hU u ((le_max_right ..).trans hm) huS⟩)
  have hcard := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_range] at hcard
  have htail' := hN₀ N ((le_max_left ..).trans hN)
  have hprefix : (2 : ℝ) * (k : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show 2 * k * M ≤ N from (le_max_right ..).trans hN)
  have hkε : (k : ℝ) * ε = 1 / 2 := by
    dsimp [ε]
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hreal : (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (M : ℝ) + ε * (N : ℝ) := by
    have hc : (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (M : ℝ) +
        (((Icc 1 N).filter (fun n => f n < δ * (n : ℝ))).card : ℝ) := by
      exact_mod_cast hcard
    exact hc.trans (add_le_add_right htail' _)
  have hscaled := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_add, ← mul_assoc, hkε] at hscaled
  have : (k : ℝ) * (((range N).filter (fun u => u ∈ S)).card : ℝ) ≤ (N : ℝ) := by
    linarith only [hscaled, hprefix]
  exact_mod_cast this

/-- Linear cumulative counts and a vanishing upper proportion of small
normalized shifts imply non-clustering in the growing-width formulation. -/
theorem not_clustering_of_cumulative_limit {f : ℕ → ℝ} {κ : ℝ} (hκ : κ ≤ 1)
    (hcount : Tendsto (fun N : ℕ => (cumulative f N : ℝ) / (N : ℝ)) atTop (𝓝 κ))
    (htail : SmallRatioTail f) : ¬ Clustering f := by
  apply not_clustering_of_badWidth
  apply badWidth_of_not_criterion
  intro hc
  obtain ⟨L, m, _, _, hobs⟩ := hc 2 le_rfl
  apply hobs (densityZero_of_smallRatioTail htail ?_)
  intro δ hδ
  obtain ⟨U, hU⟩ := eventually_good_width hκ hcount L m hδ
  refine ⟨U, fun u hu huobs => ?_⟩
  obtain ⟨w, hwL, hwsmall, hw⟩ := hU u hu
  exact lt_of_not_ge (fun h => (not_lt_of_ge hw) (huobs w hwL (hwsmall.trans h)))

end Erdos122
