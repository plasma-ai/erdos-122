module

public import Erdos122.Extension
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Sqrt

/-!
# Clustering and slow growth

A shift function built from repeated blocks can grow below any diverging bound
while satisfying the density criterion. A nondecreasing integer-valued function
has an injective shifted map and admits an integer square-root width with bounded
counts.
-/

@[expose] public section

namespace Erdos122

private theorem offset_inj {d i j a b : ℕ} (hd : 0 < d) (ha : a < d) (hb : b < d)
    (h : d * i + a = d * j + b) : i = j ∧ a = b := by
  have hij := congrArg (fun n : ℕ => n / d) h
  simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.add_zero] at hij
  exact ⟨hij, Nat.add_left_cancel (by simpa only [hij] using h)⟩

-- The second pairing coordinate gives each positive multiplicity arbitrarily late stages.
private def copies (j : ℕ) : ℕ := (Nat.unpair j).2 + 1

private def span (j : ℕ) : ℕ := 2 * (j + 1)

private def block (j : ℕ) : ℕ := span j * (copies j + 1)

private theorem span_pos (j : ℕ) : 0 < span j := by simp [span]

private theorem block_pos (j : ℕ) : 0 < block j := by
  exact Nat.mul_pos (span_pos j) (Nat.succ_pos _)

-- A stage has only complete blocks and has more blocks than its starting index.
private def stageStart (cutoff : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (cutoff 0)
  | j + 1 => stageStart cutoff j + block j * (max (stageStart cutoff j) (cutoff (j + 1)) + 1)

private theorem stageStart_strictMono (cutoff : ℕ → ℕ) : StrictMono (stageStart cutoff) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := Nat.mul_pos (block_pos j)
    (Nat.succ_pos (max (stageStart cutoff j) (cutoff (j + 1))))
  exact Nat.lt_add_of_pos_right hp

private theorem stageStart_pos (cutoff : ℕ → ℕ) (j : ℕ) : 0 < stageStart cutoff j := by
  have hzero : 0 < stageStart cutoff 0 := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact hzero.trans_le ((stageStart_strictMono cutoff).monotone (Nat.zero_le j))

private theorem le_stageStart (cutoff : ℕ → ℕ) (j : ℕ) : j ≤ stageStart cutoff j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact (Nat.succ_le_succ ih).trans ((stageStart_strictMono cutoff) (Nat.lt_succ_self j))

private theorem cutoff_le_stageStart (cutoff : ℕ → ℕ) (j : ℕ) :
    cutoff j ≤ stageStart cutoff j := by
  cases j with
  | zero => exact le_max_right _ _
  | succ j =>
    rw [stageStart]
    have h := Nat.le_mul_of_pos_left (max (stageStart cutoff j) (cutoff (j + 1)) + 1)
      (block_pos j)
    exact (le_max_right _ _).trans ((Nat.le_succ _).trans (h.trans (Nat.le_add_left _ _)))

private def stageAt (cutoff : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => stageStart cutoff j ≤ n) n

private theorem stageAt_eq {cutoff : ℕ → ℕ} {n j : ℕ}
    (hlo : stageStart cutoff j ≤ n) (hhi : n < stageStart cutoff (j + 1)) :
    stageAt cutoff n = j := by
  refine Nat.findGreatest_eq_iff.mpr ⟨(le_stageStart cutoff j).trans hlo, fun _ => hlo, ?_⟩
  intro k hjk _ hk
  exact (hhi.not_ge ((stageStart_strictMono cutoff).monotone hjk |>.trans hk))

private def shift (cutoff : ℕ → ℕ) (n : ℕ) : ℕ :=
  let j := stageAt cutoff n
  let t := ((n - stageStart cutoff j) / span j) % (copies j + 1)
  max 1 (copies j - t) * span j

private theorem shift_lower (cutoff : ℕ → ℕ) (n : ℕ) :
    span (stageAt cutoff n) ≤ shift cutoff n := by
  calc
    span (stageAt cutoff n) = 1 * span (stageAt cutoff n) := (one_mul _).symm
    _ ≤ shift cutoff n := Nat.mul_le_mul_right _ (le_max_left ..)

private theorem shift_upper (cutoff : ℕ → ℕ) (n : ℕ) :
    shift cutoff n ≤ 2 * (stageAt cutoff n + 1) ^ 2 := by
  let j := stageAt cutoff n
  have hr : copies j ≤ j + 1 := Nat.succ_le_succ (Nat.unpair_right_le j)
  have hm : max 1 (copies j - ((n - stageStart cutoff j) / span j) % (copies j + 1)) ≤
      j + 1 := max_le (Nat.succ_pos j) ((Nat.sub_le ..).trans hr)
  unfold shift
  dsimp only
  change _ * span j ≤ _
  calc
    _ ≤ (j + 1) * span j := Nat.mul_le_mul_right _ hm
    _ = 2 * (j + 1) ^ 2 := by unfold span; ring

private theorem offset_lt_stageEnd {cutoff : ℕ → ℕ} {j d : ℕ}
    (hd : d < max (stageStart cutoff j) (cutoff (j + 1)) + 1) {a : ℕ} (ha : a < block j) :
    stageStart cutoff j + block j * d + a < stageStart cutoff (j + 1) := by
  calc
    _ < stageStart cutoff j + block j * d + block j := Nat.add_lt_add_left ha _
    _ = stageStart cutoff j + block j * (d + 1) := by rw [Nat.mul_succ, Nat.add_assoc]
    _ ≤ stageStart cutoff (j + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _

private theorem shift_at_offset {cutoff : ℕ → ℕ} {j d t a : ℕ}
    (hd : d < max (stageStart cutoff j) (cutoff (j + 1)) + 1)
    (ht : t ≤ copies j) (ha : a < span j) :
    shift cutoff (stageStart cutoff j + block j * d + span j * t + a) =
      max 1 (copies j - t) * span j := by
  have ho : span j * t + a < block j := by
    calc
      span j * t + a < span j * t + span j := Nat.add_lt_add_left ha _
      _ = span j * (t + 1) := by rw [Nat.mul_succ]
      _ ≤ block j := Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)
  have hhi : stageStart cutoff j + block j * d + span j * t + a < stageStart cutoff (j + 1) := by
    simpa only [Nat.add_assoc] using offset_lt_stageEnd hd ho
  have hlo : stageStart cutoff j ≤ stageStart cutoff j + block j * d + span j * t + a := by omega
  simp only [shift, stageAt_eq hlo hhi]
  have hoffset :
      stageStart cutoff j + block j * d + span j * t + a - stageStart cutoff j =
        span j * ((copies j + 1) * d + t) + a := by
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left, block]
    ring
  rw [hoffset, Nat.mul_add_div (span_pos j), Nat.div_eq_of_lt ha, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)]

private theorem target_mem_obstructions {cutoff : ℕ → ℕ} {C j d a : ℕ}
    (hr : copies j = 2 * C + 1)
    (hd : d < max (stageStart cutoff j) (cutoff (j + 1)) + 1) (ha : a < j + 1) :
    stageStart cutoff j + block j * d + span j * copies j + a ∈
      obstructions (fun n => (shift cutoff n : ℝ)) C 2 2 := by
  classical
  let base := stageStart cutoff j + block j * d
  let u := base + span j * copies j + a
  change u ∈ _
  intro w hw hsmall
  have ha' : a < span j := by unfold span; omega
  have hshift : shift cutoff u = span j := by
    simp [u, base, shift_at_offset hd le_rfl ha']
  change (2 : ℝ) * w ≤ (shift cutoff u : ℝ) at hsmall
  rw [hshift] at hsmall
  have hsmall' : (2 : ℕ) * w ≤ span j := by exact_mod_cast hsmall
  have hinside (i : ℕ) (hi : i < w) : a + i < span j := by unfold span at *; omega
  have hcount : copies j * (w - 1) ≤ hits (fun n => (shift cutoff n : ℝ)) u w := by
    let input (p : ℕ × ℕ) := base + span j * p.1 + (a + p.2)
    have hcard : (Finset.Ioo 0 w).card = w - 1 := by simp
    unfold hits
    rw [← Finset.card_range (copies j), ← hcard, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn input
    · intro p hp
      obtain ⟨ht, hi⟩ := Finset.mem_product.mp hp
      have ht' := Finset.mem_range.mp ht
      have ⟨hi₀, hiw⟩ := Finset.mem_Ioo.mp hi
      have heval : shift cutoff (input p) = (copies j - p.1) * span j := by
        rw [show input p = stageStart cutoff j + block j * d + span j * p.1 + (a + p.2) from rfl,
          shift_at_offset hd ht'.le (hinside _ hiw), max_eq_right (by omega)]
      have hsum : input p + shift cutoff (input p) = u + p.2 := by
        rw [heval]
        dsimp [input, u]
        rw [show (copies j - p.1) * span j = span j * (copies j - p.1) by ac_rfl]
        calc
          _ = base + span j * (p.1 + (copies j - p.1)) + a + p.2 := by ring
          _ = _ := by rw [Nat.add_sub_of_le ht'.le]
      have hsum' : (input p : ℝ) + (shift cutoff (input p) : ℝ) = (u : ℝ) + (p.2 : ℝ) := by
        exact_mod_cast hsum
      have hi' : (p.2 : ℝ) < w := by exact_mod_cast hiw
      have hi₀' : (0 : ℝ) < p.2 := by exact_mod_cast hi₀
      have hn : 0 < input p := by
        have := stageStart_pos cutoff j
        dsimp [input, base]
        omega
      apply (mem_hit_indices_iff (f := fun n => (shift cutoff n : ℝ))
        (fun n _ => Nat.cast_nonneg (shift cutoff n)) u w (input p)).mpr
      refine ⟨hn, ?_, ?_⟩
      · rw [hsum']
        exact lt_add_of_pos_right _ hi₀'
      · rw [hsum']
        exact add_lt_add_right hi' _
    · intro p hp q hq hpq
      have hp' := (Finset.mem_Ioo.mp (Finset.mem_product.mp hp).2).2
      have hq' := (Finset.mem_Ioo.mp (Finset.mem_product.mp hq).2).2
      have h : span j * p.1 + (a + p.2) = span j * q.1 + (a + q.2) := by
        dsimp [input] at hpq
        omega
      obtain ⟨hfirst, hsecond⟩ := offset_inj (span_pos j) (hinside _ hp') (hinside _ hq') h
      exact Prod.ext hfirst (Nat.add_left_cancel hsecond)
  have hwidth : w ≤ 2 * (w - 1) := by omega
  have hfactor : C * w ≤ C * (2 * (w - 1)) := Nat.mul_le_mul_left _ hwidth
  exact lt_of_lt_of_le (by rw [hr]; nlinarith) hcount

/-- Every nondecreasing diverging bound eventually dominates a positive,
diverging integer-valued function satisfying the density criterion. -/
theorem exists_criterion_below {B : ℕ → ℝ} (hmono : Monotone B)
    (hB : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, (L : ℝ) ≤ B n) :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, 0 < f n) ∧
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) ∧
      (∃ N : ℕ, ∀ n ≥ N, (f n : ℝ) ≤ B n) ∧
      Criterion (fun n : ℕ => (f n : ℝ)) := by
  classical
  choose cutoff hcutoff using fun j : ℕ => hB (2 * (j + 1) ^ 2)
  refine ⟨shift cutoff, fun n => (span_pos _).trans_le (shift_lower _ n), ?_, ?_, ?_⟩
  · intro L
    refine ⟨stageStart cutoff L, fun n hn => ?_⟩
    have hstage : L ≤ stageAt cutoff n := Nat.le_findGreatest ((le_stageStart cutoff L).trans hn) hn
    exact (show L ≤ span (stageAt cutoff n) by unfold span; omega).trans (shift_lower _ n)
  · refine ⟨stageStart cutoff 0, fun n hn => ?_⟩
    have hstart : stageStart cutoff (stageAt cutoff n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => stageStart cutoff j ≤ n) (Nat.zero_le n) hn
    have hB' := hcutoff (stageAt cutoff n) (stageStart cutoff (stageAt cutoff n))
      (cutoff_le_stageStart _ _)
    exact (show (shift cutoff n : ℝ) ≤ (↑(2 * (stageAt cutoff n + 1) ^ 2 : ℕ) : ℝ) by
      exact_mod_cast shift_upper cutoff n).trans (hB'.trans (hmono hstart))
  · intro C _
    refine ⟨2, 2, by decide, by decide, ?_⟩
    intro hz
    obtain ⟨N, hN⟩ := hz (2 * (2 * C + 2) + 2)
    let j := Nat.pair N (2 * C)
    have hr : copies j = 2 * C + 1 := by simp [copies, j]
    let q := max (stageStart cutoff j) (cutoff (j + 1)) + 1
    let X := stageStart cutoff (j + 1)
    have hNX : N ≤ X :=
      (Nat.left_le_pair _ _).trans ((Nat.le_succ j).trans (le_stageStart cutoff (j + 1)))
    -- The first half of each target subinterval gives distinct obstruction starts.
    have hcount : q * (j + 1) ≤
        ((Finset.range X).filter (fun u => u ∈
          obstructions (fun n => (shift cutoff n : ℝ)) C 2 2)).card := by
      let target (p : ℕ × ℕ) := stageStart cutoff j + block j * p.1 + span j * copies j + p.2
      rw [← Finset.card_range q, ← Finset.card_range (j + 1), ← Finset.card_product]
      have hoffset {a : ℕ} (ha : a < j + 1) : span j * copies j + a < block j := by
        have ha' : a < span j := by unfold span; omega
        exact (Nat.add_lt_add_left ha' _).trans_eq (Nat.mul_succ ..).symm
      apply Finset.card_le_card_of_injOn target
      · intro p hp
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        have hd := Finset.mem_range.mp hp₁
        have ha := Finset.mem_range.mp hp₂
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by
          simpa only [target, Nat.add_assoc] using offset_lt_stageEnd hd (hoffset ha)),
          target_mem_obstructions hr hd ha⟩
      · intro p hp s hs hps
        have ha := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        have hb := Finset.mem_range.mp (Finset.mem_product.mp hs).2
        have heq : block j * p.1 + (span j * copies j + p.2) =
            block j * s.1 + (span j * copies j + s.2) := by
          dsimp [target] at hps
          omega
        obtain ⟨hfirst, hsecond⟩ := offset_inj (block_pos j) (hoffset ha) (hoffset hb) heq
        exact Prod.ext hfirst (Nat.add_left_cancel hsecond)
    have hmax : stageStart cutoff j ≤ q * (j + 1) :=
      (le_max_left _ _).trans (Nat.le_succ _ |>.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have hx : X < (2 * (2 * C + 2) + 2) * (q * (j + 1)) := by
      have hpos : 0 < q * (j + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      change stageStart cutoff (j + 1) < _
      rw [stageStart]
      change stageStart cutoff j + block j * q < _
      rw [block, span, hr]
      nlinarith
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hcount).trans (hN X hNX))) hx

/-- A nondecreasing, divergent positive integer-valued function fails to cluster. -/
theorem monotone_not_clustering_of_tendsto {f : ℕ → ℕ} (hmono : Monotone f)
    (_hpos : ∀ n : ℕ, 0 < n → 0 < f n) (hf : ∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N, L ≤ f n) :
    ¬ Clustering (fun n : ℕ => (f n : ℝ)) := by
  classical
  apply not_clustering_of_badWidth
  refine ⟨2, le_rfl, fun n => (f n).sqrt, ?_, ⟨∅, ?_, ?_⟩, ⟨0, ?_⟩⟩
  · intro L
    obtain ⟨N, hN⟩ := hf (L * L)
    exact ⟨N, fun u hu => Nat.le_sqrt.mpr (hN u hu)⟩
  · intro k
    exact ⟨0, fun n _ => by simp⟩
  · intro m
    obtain ⟨N, hN⟩ := hf (m * m)
    refine ⟨N, fun u hu _ => ?_⟩
    change (m : ℝ) * ((f u).sqrt : ℝ) ≤ (f u : ℝ)
    exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr (hN u hu))).trans (Nat.sqrt_le (f u))
  · intro u _
    let w := (f u).sqrt
    change hits (fun n => (f n : ℝ)) u w ≤ 2 * w
    have hcount : hits (fun n => (f n : ℝ)) u w ≤ (Finset.Ioo u (u + w)).card := by
      unfold hits
      apply Finset.card_le_card_of_injOn (fun n => n + f n)
      · intro n hn
        obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp hn
        change (u : ℝ) < (n : ℝ) + (f n : ℝ) at hl
        change (n : ℝ) + (f n : ℝ) < (u : ℝ) + (w : ℝ) at hr
        exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
      · have hstrict : StrictMono (fun n => n + f n) :=
          fun _ _ h => Nat.add_lt_add_of_lt_of_le h (hmono h.le)
        exact hstrict.injective.injOn
    rw [Nat.card_Ioo] at hcount
    omega

end Erdos122
