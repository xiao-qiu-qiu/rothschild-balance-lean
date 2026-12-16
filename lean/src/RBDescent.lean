import RBMoves

open Finset
namespace RB

variable {r j l : ℕ} {b : Fin r → ℤ}

private theorem stable_bounds {A : ℝ} (hr : 2 ≤ r) (ha : 1 < A) (ha' : A ≤ r)
    (h : ¬ (3 ≤ l ∧ A ≤ (l : ℝ) - 1)) : l ≤ r ∧ (l : ℝ) ≤ 2 * A := by
  by_cases hl : 3 ≤ l
  · have hlt := lt_of_not_ge (fun he => h ⟨hl, he⟩)
    have hle : (l : ℝ) < (r : ℝ) + 1 := by linarith
    have : l < r + 1 := by exact_mod_cast hle
    exact ⟨by omega, by linarith⟩
  · have hle : (l : ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
    exact ⟨by omega, by linarith⟩

/-- Each step stays in the same residue. The first move decreases the small
part, the second decreases the square sum at fixed small part. -/
theorem step (hr : 2 ≤ r) (hs : (∑ i, b i) + (l : ℤ) = j)
    (hbad : ¬ (l ≤ r ∧ Balanced b)) :
    ∃ (n : ℕ) (c : Fin r → ℤ), (∑ i, c i) + (n : ℤ) = j ∧
      score j l b < score j n c ∧
      l ≤ n + 1 ∧ (∀ u, c u - 1 ≤ b u ∧ b u ≤ c u + 1) ∧
      (n < l ∨ (n = l ∧ (∑ i, c i ^ 2) < ∑ i, b i ^ 2)) := by
  obtain ⟨i, _, hmin⟩ := exists_min_image univ b ⟨⟨0, by omega⟩, mem_univ _⟩
  have hi := fun u => hmin u (mem_univ u)
  by_cases hd : 3 ≤ l ∧ ratio b i ≤ (l : ℝ) - 1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    have ha : ratio b i ≤ n := by simpa using hd.2
    refine ⟨n, raiseAt b i, ?_, raise_improves hr (by omega) ha j, le_rfl, ?_, Or.inl (by omega)⟩
    · rw [raise_sum]
      omega
    · intro u
      by_cases h : u = i <;> simp [raiseAt, h]
      omega
  obtain ⟨hl, ha⟩ := stable_bounds hr (ratio_gt hr b i) (ratio_le hi) hd
  obtain ⟨t, _, ht⟩ := exists_max_image univ b ⟨i, mem_univ i⟩
  have hgap : b i + 2 ≤ b t := by
    by_contra h
    refine hbad ⟨hl, fun u v => ?_⟩
    have := ht u (mem_univ u)
    have := hi v
    omega
  refine ⟨l, smooth b i t, ?_, smooth_improves hr hgap ha j, by omega, ?_,
    Or.inr ⟨rfl, smooth_energy hgap⟩⟩
  · rwa [smooth_sum (show i ≠ t by rintro rfl; omega)]
  · intro u
    by_cases ht : u = t
    · simp [smooth, ht]; omega
    · by_cases h : u = i <;> simp [smooth, Function.update_of_ne ht, raiseAt, h]
      omega

/-- Descent has no box constraints on offsets and no upper bound on the input `l`. -/
theorem descent (hr : 2 ≤ r) (P : ℕ → (Fin r → ℤ) → Prop)
    (base : ∀ (n : ℕ) (c : Fin r → ℤ), (∑ i, c i) + (n : ℤ) = j → n ≤ r → Balanced c → P n c)
    (back : ∀ (l : ℕ) (b : Fin r → ℤ) (n : ℕ) (c : Fin r → ℤ),
      (∑ i, c i) + (n : ℤ) = j → score j l b < score j n c →
      l ≤ n + 1 → (∀ u, c u - 1 ≤ b u ∧ b u ≤ c u + 1) → P n c → P l b)
    (hs : (∑ i, b i) + (l : ℤ) = j) : P l b := by
  induction l using Nat.strong_induction_on generalizing b with
  | ind l outer =>
    generalize he : (∑ i, b i ^ 2).toNat = e
    induction e using Nat.strong_induction_on generalizing b with
    | ind e inner =>
      by_cases hgood : l ≤ r ∧ Balanced b
      · exact base l b hs hgood.1 hgood.2
      obtain ⟨n, c, hc, hlt, hn, near, decr⟩ := step hr hs hgood
      refine back l b n c hc hlt hn near ?_
      rcases decr with h | ⟨rfl, henergy⟩
      · exact outer n h hc
      · have hnonneg : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        exact inner (∑ i, c i ^ 2).toNat (by omega) hc rfl

end RB
