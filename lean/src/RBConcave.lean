import RBDefs

namespace RB

-- The second difference of tri contributes exactly one factor of two.
private lemma strip_tri {l : ℕ} {a b c : ℝ} (h : a * c < 2 * b ^ 2) :
    (2 ^ (-tri l) * a) * (2 ^ (-tri (l + 2)) * c) <
      (2 ^ (-tri (l + 1)) * b) ^ 2 := by
  have he : -tri (l + 1) + -tri (l + 1) = -tri l + -tri (l + 2) + 1 := by
    rw [tri_step (l + 1), tri_step l]
    omega
  have ht : (2 : ℝ) ^ (-tri (l + 1)) * 2 ^ (-tri (l + 1)) =
      2 ^ (-tri l) * 2 ^ (-tri (l + 2)) * 2 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), he,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [mul_mul_mul_comm, mul_pow, sq ((2 : ℝ) ^ (-tri (l + 1))), ht, mul_assoc _ 2]
  exact mul_lt_mul_of_pos_left h (by positivity)

private lemma same_branch (l : ℕ) {x c : ℝ} (hx : 2 ≤ x) (hc : 0 < c) :
    c * x ^ l * (c * (x + 2) ^ (l + 2)) < 2 * (c * (x + 1) ^ (l + 1)) ^ 2 := by
  have hx' : 0 < x := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ x * (x + 2))
    (show x * (x + 2) ≤ (x + 1) ^ 2 by nlinarith) l
  have hs : (x + 2) ^ 2 < 2 * (x + 1) ^ 2 := by nlinarith
  calc
    _ = c ^ 2 * ((x * (x + 2)) ^ l * (x + 2) ^ 2) := by rw [mul_pow, pow_add]; ring
    _ < c ^ 2 * (((x + 1) ^ 2) ^ l * (2 * (x + 1) ^ 2)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hp hs
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm 2 l, pow_mul, pow_succ (x + 1) l]
      ring

-- Bernoulli with base (2r-1)(r+1) and increment 1-r, without division.
private lemma junction_power {l : ℕ} {r : ℝ} (hr : 2 ≤ r) (hl : (l : ℝ) + 1 ≤ r) :
    ((2 * r - 1) * (r + 1)) ^ (l + 1) < 2 * (2 * r ^ 2) ^ (l + 1) := by
  let a := (2 * r - 1) * (r + 1)
  have ha : 0 < a := by unfold a; nlinarith
  have hb := pow_add_mul_le_add_pow ha.le
    (show 0 ≤ 2 * a + (1 - r) by unfold a; nlinarith) (l + 1)
  rw [show a + (1 - r) = 2 * r ^ 2 by unfold a; ring,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ a] at hb
  have hd : 0 < a + 2 * (l + 1 : ℝ) * (1 - r) := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ r - 1 by linarith)]
  change a ^ (l + 1) < _
  rw [pow_succ a]
  linarith only [hb, mul_pos (pow_pos ha l) hd]

private lemma junction {l : ℕ} {r : ℝ} (hr : 2 ≤ r) (hl : (l : ℝ) + 1 ≤ r) :
    (2 * r - 1) ^ l * (2 ^ (l + 1) * (r + 1) ^ (l + 2)) <
      2 * (2 ^ (l + 1) * r ^ (l + 1)) ^ 2 := by
  have hu : 0 < 2 * r - 1 := by linarith
  have hw : 0 < r + 1 := by linarith
  apply lt_of_mul_lt_mul_left _ hu.le
  calc
    _ = 2 ^ (l + 1) * ((r + 1) * ((2 * r - 1) * (r + 1)) ^ (l + 1)) := by
      rw [mul_pow, pow_succ (2 * r - 1), pow_succ (r + 1) (l + 1)]
      ring
    _ < 2 ^ (l + 1) * ((2 * r - 1) * (2 * (2 * r ^ 2) ^ (l + 1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
        (by linarith : r + 1 ≤ 2 * r - 1) (junction_power hr hl)
        (by positivity) hu) (by positivity)
    _ = _ := by rw [mul_pow (2 : ℝ) (r ^ 2)]; ring

private lemma right_branch {r j n : ℕ} (h : j ≤ n) :
    f r j n = 2 ^ (-tri n) * (2 ^ j * ((r : ℝ) + n - j) ^ n) := by
  rw [f_right h, sub_eq_neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_assoc]

theorem f_concave {r j l : ℕ} (hr : 2 ≤ r) (hj : j < r) (hl : l + 2 ≤ r) :
    f r j l * f r j (l+2) < f r j (l+1) ^ 2 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rcases lt_trichotomy (l + 1) j with h | rfl | h
  · have hj' : (j : ℝ) < r := by exact_mod_cast hj
    rw [f, ite_eq_left (by omega), f, ite_eq_left (by omega), f, ite_eq_left (by omega)]
    apply strip_tri
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← add_assoc]
    simpa only [one_mul] using same_branch l
      (show (2 : ℝ) ≤ 2 * r - j + l by linarith [Nat.cast_nonneg (α := ℝ) l])
      (show (0 : ℝ) < 1 by norm_num)
  · rw [right_branch (show l + 1 ≤ l + 2 by omega), right_branch (le_refl (l + 1)),
      f, ite_eq_left (by omega)]
    apply strip_tri
    rw [add_sub_cancel_right, show 2 * (r : ℝ) - ↑(l + 1) + l = 2 * r - 1 by
      push_cast; ring, show (r : ℝ) + ↑(l + 2) - ↑(l + 1) = r + 1 by push_cast; ring]
    exact junction hr' (by exact_mod_cast (show l + 1 ≤ r by omega))
  · have hjl : j ≤ l := by omega
    have hjl' : (j : ℝ) ≤ l := by exact_mod_cast hjl
    rw [right_branch hjl, right_branch (show j ≤ l + 2 by omega),
      right_branch (show j ≤ l + 1 by omega)]
    apply strip_tri
    rw [show (r : ℝ) + ↑(l + 2) - j = r + l - j + 2 by push_cast; ring,
      show (r : ℝ) + ↑(l + 1) - j = r + l - j + 1 by push_cast; ring]
    exact same_branch l (by linarith) (by positivity)

end RB
