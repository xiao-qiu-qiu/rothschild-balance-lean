import RBScale

open RB Finset
namespace RothschildBalance

/-- Both score identities and the strict moves. `i` minimizes the offset.
For the second move `t` can be any part at least two units above it. -/
theorem local_moves {r : ℕ} (hr : 2 ≤ r) (j : ℕ) (b : Fin r → ℤ)
    (i : Fin r) (hi : ∀ u, b i ≤ b u) :
    let H := fun (l : ℕ) (c : Fin r → ℤ) =>
      (2 : ℝ) ^ (((j : ℤ) - (l : ℤ)^2 - ∑ u, c u ^ 2) / 2) *
        (∑ u, (2 : ℝ) ^ (-c u)) ^ l
    let A := (∑ u, (2 : ℝ) ^ (-b u)) / (2 : ℝ) ^ (-b i)
    let c := Function.update b i (b i + 1)
    1 < A ∧ A ≤ r ∧ (∑ u, c u) = (∑ u, b u) + 1 ∧
    (∀ n : ℕ, H n c = H (n+1) b * ((2 - 1/A)^n / A) ∧
      (2 ≤ n → A ≤ n → H (n+1) b < H n c)) ∧
    ∀ (t : Fin r) (l : ℕ), b i + 2 ≤ b t →
      let d := Function.update c t (b t - 1)
      (∑ u, d u) = ∑ u, b u ∧ (∑ u, d u^2) < ∑ u, b u^2 ∧
      H l d = H l b * ((2 : ℝ) ^ (b t - b i - 1) *
        (1 - (1/2 - (2 : ℝ) ^ (b i - b t)) / A)^l) ∧
      ((l : ℝ) ≤ 2*A → H l b < H l d) := by
  refine ⟨ratio_gt hr b i, ratio_le hi, raise_sum b i,
    fun n => ⟨raise_ratio hr j n b i, fun hn ha => raise_improves hr hn ha j⟩,
    fun t l h => ?_⟩
  exact ⟨smooth_sum (show i ≠ t by rintro rfl; omega), smooth_energy h,
    smooth_ratio hr j l h, fun ha => smooth_improves hr h ha j⟩

end RothschildBalance
namespace RB

/-- The paper's two branches, with binomial coefficients exactly as printed. -/
theorem formula_eq (r j : ℕ) :
    (fun l : ℕ => if l ≤ j then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (j - (l : ℝ))/2) ^ l
    else (2 : ℝ) ^ ((j : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - j)^l)
      = f r j := by
  funext l
  unfold f
  split
  · have h : -tri l = -(Nat.choose l 2 : ℤ) - (l : ℤ) := by
      rw [tri, Nat.choose_succ_succ' l 1, Nat.choose_one_right, Nat.cast_add]
      ring
    rw [h, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    congr 2
    ring
  · rfl

end RB
namespace RothschildBalance

/-- Strict discrete log-concavity across both branches, the adjacent
arithmetic obstruction, and the duplicate endpoint. -/
theorem discrete_shape {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    let F := fun (a l : ℕ) => if l ≤ a then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (a - (l : ℝ))/2) ^ l
    else (2 : ℝ) ^ ((a : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - a)^l
    F j 0 = 1 ∧ F j 0 < F j 1 ∧ F j 1 < F j 2 ∧
    (∀ l, l+2 ≤ r → F j l * F j (l+2) < F j (l+1)^2) ∧
    (∀ l, l < r → F j l ≠ F j (l+1)) ∧
    (∀ l, l ≤ r → F r l = F 0 l) := by
  intro F
  have he (a : ℕ) : F a = f r a := formula_eq r a
  rw [he j, he r, he 0]
  exact ⟨by simp [f, tri], (f_start hr hj).1, (f_start hr hj).2,
    fun _ h => f_concave hr hj h, fun _ _ => f_adj_ne hr hj, fun _ h => f_endpoint h⟩

/-- The integer optimization is over the entire feasible lattice. The last
clause gives a single strict bound for all nonwinning vectors. -/
theorem integer_optimum {k j : ℕ} (hk : 3 ≤ k) (hj : j < k-1) :
    let r := k-1
    let F := fun l : ℕ => if l ≤ j then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (j - (l : ℝ))/2) ^ l
    else (2 : ℝ) ^ ((j : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - j)^l
    let H := fun (l : ℕ) (b : Fin r → ℤ) =>
      (2 : ℝ) ^ (((j : ℤ) - (l : ℤ)^2 - ∑ i, b i ^ 2) / 2) *
        (∑ i, (2 : ℝ) ^ (-b i)) ^ l
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ r ∧ (∀ l, l ≤ r → l ≠ p → F l < F p) ∧
      (∃ b : Fin r → ℤ, (∑ i, b i) + (p : ℤ) = j ∧ (∀ i t, b i ≤ b t + 1) ∧
        H p b = F p ∧ ∀ c : Fin r → ℤ, (∑ i, c i) + (p : ℤ) = j → H p c = F p →
          ∃ σ : Equiv.Perm (Fin r), ∀ i, c i = b (σ i)) ∧
      (∀ (l : ℕ) (b : Fin r → ℤ), (∑ i, b i) + (l : ℤ) = j →
        H l b ≤ F p ∧ (H l b = F p ↔ l = p ∧ ∀ i t, b i ≤ b t + 1)) ∧
      ∃ a : ℝ, 0 ≤ a ∧ a < F p ∧ ∀ (l : ℕ) (b : Fin r → ℤ),
        (∑ i, b i) + (l : ℤ) = j → (l = p ∧ ∀ i t, b i ≤ b t + 1) ∨ H l b ≤ a := by
  intro r F H
  have hr : 2 ≤ r := by unfold r; omega
  have he : F = f r j := formula_eq r j
  rw [he]
  obtain ⟨p, hp⟩ := peak_exists hr hj
  obtain ⟨b, hs, hb⟩ := balanced_exists hr hj hp.2.1
  refine ⟨p, hp.1, hp.2.1, hp.2.2, ⟨b, hs, hb, score_balanced hr hj hp.2.1 hs hb, ?_⟩,
    fun _ _ h => score_optimum hr hj hp h, score_gap hr hj hp⟩
  intro c ht hc
  exact balanced_perm hr hj hp.2.1 hs ht hb (((score_optimum hr hj hp ht).2.mp hc).2)

/-- Arithmetic normalization, including the parity of the exponent numerator. -/
theorem score_normalization {r q j l : ℕ} (m : Fin r → ℕ)
    (hs : (∑ i, m i) + l = r*q+j) :
    let b := fun i => (m i : ℤ) - q
    let E := (∑ p : {p : Fin r × Fin r // p.1 < p.2}, m p.val.1 * m p.val.2) + l * ∑ i, m i
    let T := (((r : ℤ) * q + j) ^ 2 - ((r : ℤ) * q ^ 2 + 2 * q * j + j)) / 2
    let D := (j : ℤ) - (l : ℤ)^2 - ∑ i, b i ^ 2
    (∑ i, b i) + (l : ℤ) = j ∧ 2 ∣ D ∧
    2 * (E : ℤ) = ((r : ℤ)*q+j)^2 - (l : ℤ)^2 - ∑ i, (m i : ℤ)^2 ∧
    (2 : ℝ)^E * (∑ i, (2 : ℝ) ^ (-(m i : ℤ)))^l / 2^T =
      (2 : ℝ)^(D/2) * (∑ i, (2 : ℝ)^(-b i))^l := by
  have ht := offsets_sum_iff.mpr hs
  have htotal : (∑ i, (m i : ℤ)) + (l : ℤ) = (r : ℤ)*q + j := by exact_mod_cast hs
  have he := twice_edges l m
  rw [htotal] at he
  exact ⟨ht, ⟨exponent j l (offsets q m), (exponent_exact ht).symm⟩, he, weight_scale hs⟩

end RothschildBalance
