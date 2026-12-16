import RBDefs
import Mathlib.Logic.Equiv.Fintype

open Finset

namespace RB

private def lower (j l : ℕ) : ℤ := if l ≤ j then 0 else -1

private theorem offset_bounds {r j l : ℕ} (_hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r) :
    (r : ℤ) * lower j l ≤ (j : ℤ) - l ∧ (j : ℤ) - l ≤ (r : ℤ) * (lower j l + 1) := by
  unfold lower
  split <;> simp <;> omega

-- At either endpoint, a single outlying coordinate would make the sum strictly
-- smaller or larger than the corresponding constant vector.
private theorem balanced_values {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r)
    {b : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) (hb : Balanced b) (i : Fin r) :
    b i = lower j l ∨ b i = lower j l + 1 := by
  obtain ⟨hmin, hmax⟩ := offset_bounds hr hj hl
  by_cases h : b i < lower j l
  · have hsum : ∑ t, b t < ∑ _ : Fin r, lower j l :=
      sum_lt_sum (fun t _ => by have := hb t i; omega) ⟨i, mem_univ i, h⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    omega
  by_cases h' : lower j l + 1 < b i
  · have hsum : (∑ _ : Fin r, (lower j l + 1)) < ∑ t, b t :=
      sum_lt_sum (fun t _ => by have := hb i t; omega) ⟨i, mem_univ i, h'⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    omega
  omega

theorem balanced_bounds {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r)
    {b : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) (hb : Balanced b) (i : Fin r) :
    -1 ≤ b i ∧ b i ≤ 1 := by
  have hv := balanced_values hr hj hl hs hb i
  unfold lower at hv
  split at hv <;> omega

theorem balanced_exists {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r) :
    ∃ b : Fin r → ℤ, (∑ i, b i) + (l : ℤ) = j ∧ Balanced b := by
  obtain ⟨hmin, hmax⟩ := offset_bounds hr hj hl
  rw [mul_add, mul_one] at hmax
  let k := ((j : ℤ) - l - r * lower j l).toNat
  have hk : k ≤ (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin]
    unfold k
    omega
  obtain ⟨s, _, hcard⟩ := exists_subset_card_eq hk
  refine ⟨fun i => lower j l + if i ∈ s then 1 else 0, ?_, ?_⟩
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_mem univ s (fun _ => (1 : ℤ)), univ_inter, sum_const, hcard, nsmul_eq_mul, mul_one]
    unfold k
    omega
  · intro i t
    dsimp
    split <;> split <;> omega

private theorem count_upper {r : ℕ} {a : ℤ} {b : Fin r → ℤ}
    (hv : ∀ i, b i = a ∨ b i = a + 1) :
    (∑ i, b i) = r * a + ((univ.filter fun i => b i = a + 1).card : ℤ) := by
  calc
    _ = ∑ i, (a + if b i = a + 1 then 1 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      have := hv i
      split <;> omega
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_boole]

theorem balanced_perm {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r)
    {b c : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) (ht : (∑ i, c i) + (l : ℤ) = j)
    (hb : Balanced b) (hc : Balanced c) : ∃ σ : Equiv.Perm (Fin r), ∀ i, c i = b (σ i) := by
  have vb := balanced_values hr hj hl hs hb
  have vc := balanced_values hr hj hl ht hc
  rw [count_upper vb] at hs
  rw [count_upper vc] at ht
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    (univ.filter fun i => c i = lower j l + 1)
    (univ.filter fun i => b i = lower j l + 1) (by omega)
  refine ⟨σ, fun i => ?_⟩
  have hi := mem_map' σ.toEmbedding (a := i) (s := univ.filter fun t => c t = lower j l + 1)
  rw [hσ] at hi
  simp only [Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and] at hi
  have hbi := vb (σ i)
  have hci := vc i
  omega

private theorem twice_tri (l : ℕ) : 2 * tri l = (l : ℤ) ^ 2 + l := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq l 1)
  rw [Nat.choose_one_right] at h
  push_cast at h
  unfold tri
  linarith

theorem score_balanced {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l ≤ r)
    {b : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) (hb : Balanced b) :
    score j l b = f r j l := by
  have hv := balanced_values hr hj hl hs hb
  have htri := twice_tri l
  have hreal : (∑ i, (b i : ℝ)) + (l : ℝ) = j := by exact_mod_cast hs
  unfold score f
  split
  next h =>
    simp only [lower, ite_eq_left h, zero_add] at hv
    have hsq : ∑ i, b i ^ 2 = ∑ i, b i := by
      refine sum_congr rfl fun i _ => ?_
      rcases hv i with hi | hi <;> simp [hi]
    have he : exponent j l b = -tri l + (l : ℤ) := by
      rw [exponent, hsq]
      omega
    -- Absorb the extra factor 2^l into the mass to match the integer base in f.
    have hm : 2 * mass b = 2 * (r : ℝ) - j + l := by
      calc
        _ = ∑ i, (2 - (b i : ℝ)) := by
          rw [mass, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rcases hv i with hi | hi <;> norm_num [hi]
        _ = _ := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_assoc, ← mul_pow, hm]
  next h =>
    simp only [lower, ite_eq_right h, neg_add_cancel] at hv
    have hsq : ∑ i, b i ^ 2 = -(∑ i, b i) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases hv i with hi | hi <;> norm_num [hi]
    have he : exponent j l b = (j : ℤ) - tri l := by
      rw [exponent, hsq]
      omega
    have hm : mass b = (r : ℝ) + l - j := by
      calc
        _ = ∑ i, (1 - (b i : ℝ)) := by
          refine sum_congr rfl fun i _ => ?_
          rcases hv i with hi | hi <;> norm_num [hi]
        _ = _ := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith
    rw [he, hm]

end RB
