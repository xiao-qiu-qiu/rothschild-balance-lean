import RBDefs

namespace RB

theorem f_endpoint {r l : ℕ} (hl : l ≤ r) : f r r l = f r 0 l := by
  rw [f_right (Nat.zero_le l), f, ite_eq_left hl]
  simp only [Nat.cast_zero, zero_sub, sub_zero, show 2 * (r : ℝ) - r = r by ring]

private theorem adj_scale (k : ℤ) (l : ℕ) :
    (2 : ℝ) ^ (k - tri l) = (2 : ℝ) ^ (k - tri (l + 1)) * 2 ^ (l + 1) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), tri_step]
  congr 1
  ring

-- Extract the same positive factor from both scores, leaving integer powers.
private theorem adjacent_pair {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) (l : ℕ) :
    ∃ x : ℕ, 2 ≤ x ∧ ∃ c : ℝ, 0 < c ∧
      f r j l = c * (2 ^ (l + 1) * (x : ℝ) ^ l) ∧
      f r j (l + 1) = c * ((x : ℝ) + 1) ^ (l + 1) := by
  by_cases h : l < j
  · refine ⟨2 * r - j + l, by omega, (2 : ℝ) ^ (-tri (l + 1)), by positivity, ?_, ?_⟩
    · have hs := adj_scale 0 l
      rw [zero_sub, zero_sub] at hs
      rw [f, ite_eq_left h.le, Nat.cast_add, Nat.cast_sub (by omega : j ≤ 2 * r),
        Nat.cast_mul, Nat.cast_ofNat, hs, mul_assoc]
    · rw [f, ite_eq_left (show l + 1 ≤ j from h), Nat.cast_add, Nat.cast_one, Nat.cast_add,
        Nat.cast_sub (by omega : j ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, add_assoc]
  · have hjl : j ≤ l := by omega
    refine ⟨r + l - j, by omega, (2 : ℝ) ^ ((j : ℤ) - tri (l + 1)), by positivity, ?_, ?_⟩
    · rw [f_right hjl, Nat.cast_sub (by omega : j ≤ r + l), Nat.cast_add,
        adj_scale, mul_assoc]
    · rw [f_right (show j ≤ l + 1 by omega), Nat.cast_sub (by omega : j ≤ r + l)]
      push_cast
      ring

theorem f_pos {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) (l : ℕ) : 0 < f r j l := by
  obtain ⟨x, hx, c, hc, h, _⟩ := adjacent_pair hr hj l
  rw [h]
  have : 0 < x := by omega
  positivity

theorem f_start {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    f r j 0 < f r j 1 ∧ f r j 1 < f r j 2 := by
  constructor
  · obtain ⟨x, hx, c, hc, h₀, h₁⟩ := adjacent_pair hr hj 0
    rw [h₀, h₁]
    apply mul_lt_mul_of_pos_left _ hc
    have : 2 ≤ (x : ℝ) := by exact_mod_cast hx
    norm_num
    linarith
  · obtain ⟨x, hx, c, hc, h₁, h₂⟩ := adjacent_pair hr hj 1
    rw [h₁, h₂]
    apply mul_lt_mul_of_pos_left _ hc
    have : 2 ≤ (x : ℝ) := by exact_mod_cast hx
    norm_num
    nlinarith [sq_nonneg ((x : ℝ) - 2)]

theorem f_adj_ne {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    f r j l ≠ f r j (l + 1) := by
  by_cases h : l = 0
  · subst l
    exact (f_start hr hj).1.ne
  obtain ⟨x, hx, c, hc, h₀, h₁⟩ := adjacent_pair hr hj l
  rw [h₀, h₁]
  intro heq
  have he : 2 ^ (l + 1) * x ^ l = (x + 1) ^ (l + 1) := by
    exact_mod_cast mul_left_cancel₀ hc.ne' heq
  have hcop : Nat.Coprime x (x + 1) := by simp [Nat.Coprime]
  have hd : x ^ l ∣ (x + 1) ^ (l + 1) := he ▸ dvd_mul_left _ _
  exact (one_lt_pow₀ (show 1 < x by omega) h).ne' ((hcop.pow l (l + 1)).eq_one_of_dvd hd)

end RB
