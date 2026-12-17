/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.NoncrossingTreeCoding
import BGW.Skorokhod.CompleteMetricInterpolation

/-! Time change for the dominant-subtree walk in Theorem 5.4 and Remark 5.9. -/

public section

open scoped ENNReal NNReal BigOperators

namespace TriangulatingStableLaminations.Proofs.ModifiedTree

open BGW BGW.Skorokhod

private theorem tc_sum_take_sub_le {l : List ℤ} (h : ∀ a ∈ l, -1 ≤ a) {i j : ℕ}
    (hij : i ≤ j) : (l.take i).sum - ((j : ℤ) - i) ≤ (l.take j).sum := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h' | h'
    · subst h'
      simp
    · have hprev := ih (by omega)
      rcases lt_or_ge j l.length with hj | hj
      · rw [List.sum_take_succ _ _ hj]
        have := h _ (List.getElem_mem hj)
        push_cast at hprev ⊢
        linarith
      · rw [List.take_of_length_le (by omega : l.length ≤ j + 1)]
        rw [List.take_of_length_le hj] at hprev
        push_cast at hprev ⊢
        linarith

private theorem tc_bound_one (s0 M R : ℝ) (hM : 1 ≤ M) (hs0 : 0 ≤ s0) (hR : 0 ≤ R) :
    1 / M ≤ (s0 + R + 1) / (s0 + M + R) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hM), mul_nonneg hR (sub_nonneg.2 hM)]

private theorem tc_bound_up (s0 M R i : ℝ) (hi : 0 ≤ i) (hiM : i + 1 ≤ M) (hs0 : 0 ≤ s0)
    (hR : 0 ≤ R) :
    (i + 1) / M - (s0 + i) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) := by
  have hM : 0 < M := by linarith
  have hN : 0 < s0 + M + R := by linarith
  have key : (i + 1) / M ≤ (2 * s0 + i + R + 1) / (s0 + M + R) := by
    rw [div_le_div_iff₀ hM hN]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hiM), mul_nonneg hR (sub_nonneg.2 hiM),
      mul_nonneg hs0 hM.le]
  have e : (2 * s0 + i + R + 1) / (s0 + M + R) - (s0 + i) / (s0 + M + R) =
      (s0 + R + 1) / (s0 + M + R) := by
    rw [div_sub_div_same]
    congr 1
    ring
  linarith

private theorem tc_bound_down (s0 M R i : ℝ) (hi : 0 ≤ i) (hM : 1 ≤ M) (hs0 : 0 ≤ s0)
    (hR : 0 ≤ R) :
    (s0 + i + 1) / (s0 + M + R) - i / M ≤ (s0 + R + 1) / (s0 + M + R) := by
  have hN : 0 < s0 + M + R := by linarith
  have h1 : i / (s0 + M + R) ≤ i / M :=
    div_le_div_of_nonneg_left hi (by linarith) (by linarith)
  have e : (s0 + i + 1) / (s0 + M + R) = (s0 + 1) / (s0 + M + R) + i / (s0 + M + R) := by
    rw [← add_div]
    congr 1
    ring
  have h2 : (s0 + 1) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  linarith

private theorem tc_bound_end (s0 M R : ℝ) (hs0 : 0 ≤ s0) (hN : 0 < s0 + M + R) :
    1 - (s0 + M) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
  linarith

private theorem tc_dist_le {a b : ℤ} {B D : ℝ} (hB : 0 < B)
    (h : |((a - b : ℤ) : ℝ)| ≤ D) :
    dist ((a : ℝ) / B) ((b : ℝ) / B) ≤ D / B := by
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hB]
  push_cast at h
  exact div_le_div_of_nonneg_right h hB.le

private theorem tc_stepPath_apply (x : List ℤ) (B : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    BGW.Skorokhod.stepPath x B s = ((x.take ⌊(x.length : ℝ) * s⌋₊).sum : ℝ) / B := rfl

/-- A monotone time change through the block nodes of a contiguous tree-code block. -/
theorem exists_block_timeChange (pre y suf : List ℤ)
    (hx : IsTreeExcursion (pre ++ y ++ suf)) (hy : IsTreeExcursion y)
    (hpre : 1 ≤ pre.length) (B : ℝ) (hB : 0 < B) :
    ∃ σ : BGW.Skorokhod.TimeChange 1,
      (∀ k : ℕ, 0 < k → k < y.length → ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = ((pre.length + k : ℕ) : ℝ) / (pre ++ y ++ suf).length ∧
          (σ s : ℝ) = (k : ℝ) / y.length) ∧
      (∀ s, |(σ s : ℝ) - s| ≤ ((pre.length + suf.length + 1 : ℕ) : ℝ) /
        (pre ++ y ++ suf).length) ∧
      (∀ s, dist (BGW.Skorokhod.stepPath (pre ++ y ++ suf) B s)
        (BGW.Skorokhod.stepPath y B (σ s)) ≤ ((pre.length + suf.length : ℕ) : ℝ) / B) := by
  obtain ⟨hxge, hxsum, hxpre⟩ := hx
  obtain ⟨hyge, hysum, hypre⟩ := hy
  have hlen : (pre ++ y ++ suf).length = pre.length + y.length + suf.length := by
    simp only [List.length_append]
  have hM1 : 1 ≤ y.length := by
    rcases Nat.eq_zero_or_pos y.length with h | h
    · rw [List.eq_nil_of_length_eq_zero h] at hysum
      simp at hysum
    · exact h
  -- prefix sums
  have hblock : ∀ i ≤ y.length, ((pre ++ y ++ suf).take (pre.length + i)).sum =
      ((pre ++ y ++ suf).take pre.length).sum + (y.take i).sum := by
    intro i hi
    rw [List.append_assoc, List.take_length_add_append, List.take_left,
      List.take_append_of_le_length hi, List.sum_append]
  have hSxN : ((pre ++ y ++ suf).take (pre ++ y ++ suf).length).sum = -1 := by
    rw [List.take_length]
    exact hxsum
  have hSxup : ∀ k ≤ (pre ++ y ++ suf).length,
      ((pre ++ y ++ suf).take k).sum ≤ ((pre ++ y ++ suf).length : ℤ) - k - 1 := by
    intro k hk
    have := tc_sum_take_sub_le hxge hk
    rw [hSxN] at this
    linarith
  have hSxlow : ∀ k ≤ (pre ++ y ++ suf).length, -1 ≤ ((pre ++ y ++ suf).take k).sum := by
    intro k hk
    rcases Nat.lt_or_ge k (pre ++ y ++ suf).length with h | h
    · have := hxpre k h
      linarith
    · rw [show k = (pre ++ y ++ suf).length by omega, hSxN]
  have hSyM : (y.take y.length).sum = -1 := by rw [List.take_length]; exact hysum
  have hSyM1 : (y.take (y.length - 1)).sum = 0 := by
    have h1 := hypre (y.length - 1) (by omega)
    have h2 := tc_sum_take_sub_le hyge (show y.length - 1 ≤ y.length by omega)
    rw [hSyM] at h2
    push_cast [Nat.cast_sub hM1] at h2
    linarith
  have hSs0 : 0 ≤ ((pre ++ y ++ suf).take pre.length).sum ∧
      ((pre ++ y ++ suf).take pre.length).sum ≤ suf.length := by
    refine ⟨hxpre _ (by omega), ?_⟩
    have h1 := hblock y.length le_rfl
    rw [hSyM] at h1
    have h2 := hSxup (pre.length + y.length) (by omega)
    rw [h1, hlen] at h2
    push_cast at h2
    linarith
  -- nodes
  set s0 := pre.length with hs0def
  set M := y.length with hMdef
  set R := suf.length with hRdef
  set N := (pre ++ y ++ suf).length with hNdef
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hs0R : (1 : ℝ) ≤ s0 := by exact_mod_cast hpre
  have hRR : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hNR : (N : ℝ) = s0 + M + R := by rw [hlen]; norm_num
  have hNpos : (0 : ℝ) < N := by rw [hNR]; linarith
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let Xn : ℕ → ℕ := fun i => if i = 0 then 0 else if i < M then s0 + i else N
  have hXn_gap : ∀ i j, i ≤ j → j ≤ M → Xn i + (j - i) ≤ Xn j := by
    intro i j hij hjM
    simp only [Xn]
    split_ifs <;> omega
  have hXn_le : ∀ i ≤ M, Xn i ≤ N := by
    intro i hi
    simp only [Xn]
    split_ifs <;> omega
  have hXn_low : ∀ i < M, Xn i ≤ s0 + i := by
    intro i hi
    simp only [Xn]
    split_ifs <;> omega
  have hXn_high : ∀ i, 0 < i → i ≤ M → s0 + i ≤ Xn i := by
    intro i hi hiM
    simp only [Xn]
    split_ifs <;> omega
  have hXn_mid : ∀ i, 0 < i → i < M → Xn i = s0 + i := by
    intro i hi hiM
    simp only [Xn]
    split_ifs <;> omega
  have hXn0 : Xn 0 = 0 := by simp [Xn]
  have hXnM : Xn M = N := by
    simp only [Xn]
    split_ifs <;> omega
  let xnode : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(Xn i : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast hXn_le i (by omega))⟩
  let ynode : Fin (M + 1) → Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨(i : ℝ) / M, div_nonneg (Nat.cast_nonneg _) (by linarith),
      (div_le_one (by linarith)).mpr (by exact_mod_cast (show (i : ℕ) ≤ M by omega))⟩
  obtain ⟨σ, hσnode, -⟩ := exists_timeChange_of_finite_secant_bounds
    xnode ynode 0 (Fin.last M)
    (by simp [xnode, hXn0]) (by simp [xnode, hXnM, hN0])
    (by simp [ynode]) (by simp [ynode, hM0])
    (c := 1 / M) (C := N) (by positivity)
    (by
      calc (1 : ℝ) / M ≤ 1 := (div_le_one (by linarith)).mpr hMR
        _ ≤ N := by rw [hNR]; linarith)
    (by
      intro i j hij
      have hij' : (Xn i : ℝ) / N ≤ Xn j / N := hij
      rw [div_le_div_iff_of_pos_right hNpos] at hij'
      have hle : (i : ℕ) ≤ j := by
        by_contra hlt
        have h1 := hXn_gap j i (by omega) (by omega)
        have h2 : (Xn j : ℝ) + 1 ≤ Xn i := by exact_mod_cast (by omega : Xn j + 1 ≤ Xn i)
        linarith
      have hgap : ((Xn i : ℕ) : ℝ) + (((j : ℕ) : ℝ) - (i : ℕ)) ≤ Xn j := by
        have h1 := hXn_gap i j hle (by omega)
        have hc : ((Xn i + (j - i) : ℕ) : ℝ) ≤ Xn j := by exact_mod_cast h1
        push_cast [Nat.cast_sub hle] at hc
        linarith
      have hdij : (0 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
        have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hle
        linarith
      have hup : (Xn j : ℝ) - Xn i ≤ N * (((j : ℕ) : ℝ) - (i : ℕ)) := by
        rcases Nat.eq_or_lt_of_le hle with h | h
        · rw [h]
          simp
        · have h1 : (Xn j : ℝ) ≤ N := by exact_mod_cast hXn_le j (by omega)
          have h2 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) - (i : ℕ) := by
            have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
            linarith
          have h3 : (0 : ℝ) ≤ Xn i := Nat.cast_nonneg _
          nlinarith
      simp only [xnode, ynode]
      rw [div_sub_div_same, div_sub_div_same]
      constructor
      · rw [one_div_mul_eq_div]
        apply div_le_div_of_nonneg_right _ (by linarith)
        rw [div_le_iff₀ hNpos]
        linarith [mul_comm (N : ℝ) (((j : ℕ) : ℝ) - (i : ℕ))]
      · have e : (N : ℝ) * (((Xn j : ℝ) - Xn i) / N) = (Xn j : ℝ) - Xn i := by
          field_simp
        rw [e]
        exact (div_le_self hdij hMR).trans (by linarith))
  have hσval : ∀ i (hi : i ≤ M), (σ (xnode ⟨i, by omega⟩) : ℝ) = (i : ℝ) / M := by
    intro i hi
    exact congrArg Subtype.val (hσnode ⟨i, by omega⟩)
  have hlow : ∀ i (hi : i ≤ M) (s : Set.Icc (0 : ℝ) 1), (Xn i : ℝ) / N ≤ s →
      (i : ℝ) / M ≤ σ s := by
    intro i hi s hs
    rw [← hσval i hi]
    exact σ.monotone (show xnode ⟨i, by omega⟩ ≤ s from hs)
  have hupp : ∀ i (hi : i ≤ M) (s : Set.Icc (0 : ℝ) 1), (s : ℝ) < Xn i / N →
      (σ s : ℝ) < (i : ℝ) / M := by
    intro i hi s hs
    rw [← hσval i hi]
    exact σ.strictMono (show s < xnode ⟨i, by omega⟩ from hs)
  -- the pointwise analysis
  have hcase : ∀ s : Set.Icc (0 : ℝ) 1,
      |(σ s : ℝ) - s| ≤ ((s0 + R + 1 : ℕ) : ℝ) / N ∧
        |((pre ++ y ++ suf).take ⌊(N : ℝ) * s⌋₊).sum -
          (y.take ⌊(M : ℝ) * σ s⌋₊).sum| ≤
          (s0 : ℤ) + R := by
    intro s
    have hs0' : (0 : ℝ) ≤ s := s.2.1
    have hs1' : (s : ℝ) ≤ 1 := s.2.2
    have hu0 : (0 : ℝ) ≤ σ s := (σ s).2.1
    have hu1 : (σ s : ℝ) ≤ 1 := (σ s).2.2
    have hMu : (0 : ℝ) ≤ M * σ s := mul_nonneg (Nat.cast_nonneg _) hu0
    set k := ⌊(N : ℝ) * s⌋₊ with hkdef
    have hk1 : (k : ℝ) ≤ N * s := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hs0')
    have hk2 : (N : ℝ) * s < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ≤ N := by
      have : (k : ℝ) ≤ N := hk1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hs1')
      exact_mod_cast this
    have hδ : ((s0 + R + 1 : ℕ) : ℝ) / N = ((s0 : ℝ) + R + 1) / (s0 + M + R) := by
      rw [hNR]
      norm_num
    rw [hδ]
    have hsk : (k : ℝ) / N ≤ s := by rw [div_le_iff₀ hNpos, mul_comm]; exact hk1
    have hsk' : (s : ℝ) < (k + 1) / N := by rw [lt_div_iff₀ hNpos, mul_comm]; exact hk2
    rcases Nat.lt_or_ge k s0 with hA | hBC
    · -- before the block
      have hu : (σ s : ℝ) < 1 / M := by
        have := hupp 1 hM1 s (by
          calc (s : ℝ) < (k + 1) / N := hsk'
            _ ≤ Xn 1 / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show k + 1 ≤ Xn 1 by
                have := hXn_high 1 (by omega) hM1; omega))
        simpa using this
      have hfl : ⌊(M : ℝ) * σ s⌋₊ = 0 := by
        rw [Nat.floor_eq_zero, mul_comm]
        rwa [lt_div_iff₀ (by linarith)] at hu
      have h1 := tc_bound_one s0 M R hMR (by linarith) hRR
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · linarith
        · have hs : (s : ℝ) < s0 / N := by
            calc (s : ℝ) < (k + 1) / N := hsk'
              _ ≤ s0 / N := by
                apply div_le_div_of_nonneg_right _ hNpos.le
                exact_mod_cast (show k + 1 ≤ s0 by omega)
          rw [hNR] at hs
          have h2 : (s0 : ℝ) / (s0 + M + R) ≤ (s0 + R + 1) / (s0 + M + R) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          linarith
      · rw [hfl, List.take_zero, List.sum_nil, sub_zero]
        have hlo := hxpre k (by omega)
        have hup := tc_sum_take_sub_le hxge (show k ≤ s0 by omega)
        have hs0R' := hSs0.2
        rw [abs_le]
        constructor <;> omega
    rcases Nat.lt_or_ge k (s0 + M) with hB' | hC
    · -- inside the block
      obtain ⟨i, hi⟩ : ∃ i, k = s0 + i := ⟨k - s0, by omega⟩
      have hiM : i < M := by omega
      have hlo : (i : ℝ) / M ≤ σ s := hlow i hiM.le s (by
        calc ((Xn i : ℕ) : ℝ) / N ≤ k / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show Xn i ≤ k by have := hXn_low i hiM; omega)
          _ ≤ s := hsk)
      have hhi : (σ s : ℝ) < (↑(i + 1) : ℝ) / M := hupp (i + 1) (by omega) s (by
        calc (s : ℝ) < (k + 1) / N := hsk'
          _ ≤ Xn (i + 1) / N := by
            apply div_le_div_of_nonneg_right _ hNpos.le
            exact_mod_cast (show k + 1 ≤ Xn (i + 1) by
              have := hXn_high (i + 1) (by omega) (by omega); omega))
      have hfl : ⌊(M : ℝ) * σ s⌋₊ = i := by
        rw [Nat.floor_eq_iff hMu, mul_comm]
        rw [div_le_iff₀ (by linarith)] at hlo
        rw [lt_div_iff₀ (by linarith)] at hhi
        push_cast at hhi
        exact ⟨hlo, hhi⟩
      have hiR : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      have hiM' : (i : ℝ) + 1 ≤ M := by exact_mod_cast hiM
      have hki : (k : ℝ) = s0 + i := by rw [hi]; norm_num
      have hsk2 : ((s0 : ℝ) + i) / (s0 + M + R) ≤ s := by
        rw [← hNR, ← hki]
        exact hsk
      have hsk3 : (s : ℝ) < ((s0 : ℝ) + i + 1) / (s0 + M + R) := by
        rw [← hNR, ← hki]
        exact hsk'
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · have := tc_bound_up s0 M R i hiR hiM' (by linarith) hRR
          push_cast at hhi
          linarith
        · have := tc_bound_down s0 M R i hiR hMR (by linarith) hRR
          linarith
      · rw [hfl, hi, hblock i hiM.le, add_sub_cancel_right]
        have h1 := hSs0.1
        have h2 := hSs0.2
        rw [abs_le]
        constructor <;> omega
    · -- after the block
      have hlo : ((M - 1 : ℕ) : ℝ) / M ≤ σ s := hlow (M - 1) (by omega) s (by
        calc ((Xn (M - 1) : ℕ) : ℝ) / N ≤ k / N := by
              apply div_le_div_of_nonneg_right _ hNpos.le
              exact_mod_cast (show Xn (M - 1) ≤ k by
                have := hXn_low (M - 1) (by omega); omega)
          _ ≤ s := hsk)
      have hMm1 : ((M - 1 : ℕ) : ℝ) = M - 1 := by rw [Nat.cast_sub hM1]; norm_num
      have hm1 : M - 1 ≤ ⌊(M : ℝ) * σ s⌋₊ := by
        apply Nat.le_floor
        have h := hlo
        rw [div_le_iff₀ (by linarith)] at h
        rw [mul_comm]
        exact h
      have hm2 : ⌊(M : ℝ) * σ s⌋₊ ≤ M := by
        have h := Nat.floor_le hMu
        have : (⌊(M : ℝ) * σ s⌋₊ : ℝ) ≤ M :=
          h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu1)
        exact_mod_cast this
      rw [hMm1] at hlo
      constructor
      · rw [abs_sub_le_iff]
        constructor
        · have hks : ((s0 : ℝ) + M) / (s0 + M + R) ≤ s := by
            rw [← hNR]
            calc ((s0 : ℝ) + M) / N ≤ k / N := by
                  apply div_le_div_of_nonneg_right _ hNpos.le
                  exact_mod_cast hC
              _ ≤ s := hsk
          have := tc_bound_end s0 M R (by linarith) (by linarith)
          linarith
        · have h1 := tc_bound_one s0 M R hMR (by linarith) hRR
          have h2 : (1 : ℝ) - (M - 1) / M = 1 / M := by rw [sub_div, div_self hM0]; ring
          linarith
      · have hval : (y.take ⌊(M : ℝ) * σ s⌋₊).sum = 0 ∨
            (y.take ⌊(M : ℝ) * σ s⌋₊).sum = -1 := by
          have hfst : ⌊(M : ℝ) * σ s⌋₊ = M - 1 ∨ ⌊(M : ℝ) * σ s⌋₊ = M := by
            omega
          rcases hfst with h | h
          · left
            rw [h]
            exact hSyM1
          · right
            rw [h]
            exact hSyM
        have hup := hSxup k hkN
        have hlo' := hSxlow k hkN
        rw [abs_le]
        rcases hval with h | h <;> rw [h] <;> constructor <;> omega
  refine ⟨σ, fun k hk hkM => ⟨xnode ⟨k, by omega⟩, ?_, hσval k (by omega)⟩, fun s => ?_,
    fun s => ?_⟩
  · simp only [xnode, hXn_mid k hk hkM]
  · exact (hcase s).1
  · rw [tc_stepPath_apply, tc_stepPath_apply]
    apply tc_dist_le hB
    have h := (hcase s).2
    have h' : |(((pre ++ y ++ suf).take ⌊(N : ℝ) * s⌋₊).sum -
        (y.take ⌊(M : ℝ) * σ s⌋₊).sum : ℤ)| ≤ ((s0 + R : ℕ) : ℤ) := by
      push_cast
      exact h
    exact_mod_cast h'

/-- The distance to the zero path bounds every evaluation. -/
theorem abs_eval_le_dist_zero (f : BGW.Skorokhod.D 1 ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    |f t| ≤ dist f (BGW.Skorokhod.ofContinuous (ContinuousMap.const _ 0)) := by
  let z : BGW.Skorokhod.D 1 ℝ := BGW.Skorokhod.ofContinuous (ContinuousMap.const _ 0)
  change |f t| ≤ dist f z
  rw [BGW.Skorokhod.dist_eq_j1Dist, BGW.Skorokhod.j1Dist]
  let _ : Nonempty (BGW.Skorokhod.TimeChange 1) := ⟨OrderIso.refl _⟩
  apply le_ciInf
  intro σ
  apply le_max_of_le_right
  refine le_ciSup_of_le (BGW.Skorokhod.bddAbove_range_dist f z σ) t ?_
  change |f t| ≤ dist (f t) 0
  rw [Real.dist_eq, sub_zero]

end TriangulatingStableLaminations.Proofs.ModifiedTree
