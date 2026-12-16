import RBDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

open Finset
noncomputable section
namespace RB

variable {r j l : ℕ} {b : Fin r → ℤ} {i t : Fin r}

def ratio (b : Fin r → ℤ) (i : Fin r) := mass b / (2 : ℝ) ^ (-b i)

def raiseAt (b : Fin r → ℤ) (i : Fin r) := Function.update b i (b i + 1)

def smooth (b : Fin r → ℤ) (i t : Fin r) := Function.update (raiseAt b i) t (b t - 1)

theorem mass_pos (hr : 2 ≤ r) (b : Fin r → ℤ) : 0 < mass b := by
  exact sum_pos (fun _ _ => by positivity) ⟨⟨0, by omega⟩, mem_univ _⟩

theorem score_pos (hr : 2 ≤ r) (j l : ℕ) (b : Fin r → ℤ) : 0 < score j l b :=
  mul_pos (by positivity) (pow_pos (mass_pos hr b) _)

theorem ratio_gt (hr : 2 ≤ r) (b : Fin r → ℤ) (i : Fin r) : 1 < ratio b i := by
  obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card
    (show 1 < Fintype.card (Fin r) by rw [Fintype.card_fin]; omega) i
  rw [ratio, one_lt_div (by positivity), mass, ← sum_erase_add _ _ (mem_univ i)]
  exact lt_add_of_pos_left _ (sum_pos (fun _ _ => by positivity)
    ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩⟩)

theorem ratio_le (hi : ∀ u, b i ≤ b u) : ratio b i ≤ r := by
  rw [ratio, div_le_iff₀ (by positivity), mass]
  calc
    _ ≤ ∑ _ : Fin r, (2 : ℝ) ^ (-b i) := sum_le_sum fun u _ =>
      zpow_le_zpow_right₀ (by norm_num) (neg_le_neg (hi u))
    _ = _ := by simp

private theorem update_sum {M : Type} [AddCommGroup M] (φ : ℤ → M)
    (b : Fin r → ℤ) (i : Fin r) (v : ℤ) :
    (∑ u, φ (Function.update b i v u)) = (∑ u, φ (b u)) - φ (b i) + φ v := by
  rw [← sum_erase_add _ (fun u => φ (Function.update b i v u)) (mem_univ i),
    ← sum_erase_add _ (fun u => φ (b u)) (mem_univ i), Function.update_self,
    add_sub_cancel_right]
  congr 1
  exact sum_congr rfl fun u hu => by rw [Function.update_of_ne (mem_erase.mp hu).1]

theorem raise_sum (b : Fin r → ℤ) (i : Fin r) :
    (∑ u, raiseAt b i u) = (∑ u, b u) + 1 := by
  unfold raiseAt
  rw [update_sum (fun x => x)]
  ring

private theorem smooth_sum_aux {M : Type} [AddCommGroup M] (φ : ℤ → M) (h : i ≠ t) :
    (∑ u, φ (smooth b i t u)) =
      (∑ u, φ (b u)) - φ (b i) + φ (b i + 1) - φ (b t) + φ (b t - 1) := by
  unfold smooth raiseAt
  rw [update_sum, update_sum, Function.update_of_ne h.symm]

theorem smooth_sum (h : i ≠ t) : (∑ u, smooth b i t u) = ∑ u, b u := by
  rw [smooth_sum_aux (fun x => x) h]
  ring

theorem smooth_energy (h : b i + 2 ≤ b t) :
    (∑ u, smooth b i t u ^ 2) < ∑ u, b u ^ 2 := by
  have hit : i ≠ t := by rintro rfl; omega
  rw [smooth_sum_aux (fun x => x ^ 2) hit]
  linarith

theorem raise_ratio (hr : 2 ≤ r) (j n : ℕ) (b : Fin r → ℤ) (i : Fin r) :
    score j n (raiseAt b i) = score j (n+1) b * ((2 - 1 / ratio b i) ^ n / ratio b i) := by
  have hS := mass_pos hr b
  have he : exponent j n (raiseAt b i) = exponent j (n+1) b + ((n : ℤ) + -b i) := by
    unfold exponent raiseAt
    rw [update_sum (fun x => x ^ 2), Nat.cast_add, Nat.cast_one]
    rw [← Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
    congr 1
    ring
  have hm : mass (raiseAt b i) = mass b / 2 * (2 - 1 / ratio b i) := by
    unfold mass raiseAt
    rw [update_sum (fun x => (2 : ℝ) ^ (-x)), show -(b i + 1) = -b i - 1 by ring,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    unfold ratio mass at *
    field_simp
    ring
  unfold score
  rw [he, hm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, mul_pow, div_pow, pow_succ]
  unfold ratio
  field_simp

theorem smooth_ratio (hr : 2 ≤ r) (j l : ℕ) (h : b i + 2 ≤ b t) :
    score j l (smooth b i t) = score j l b * ((2 : ℝ) ^ (b t - b i - 1) *
      (1 - (1/2 - (2 : ℝ) ^ (b i - b t)) / ratio b i) ^ l) := by
  have hit : i ≠ t := by rintro rfl; omega
  have hS := mass_pos hr b
  have he : exponent j l (smooth b i t) = exponent j l b + (b t - b i - 1) := by
    unfold exponent
    rw [smooth_sum_aux (fun x => x ^ 2) hit,
        ← Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
    congr 1
    ring
  have hm : mass (smooth b i t) = mass b * (1 - (1/2 - (2 : ℝ) ^ (b i - b t)) / ratio b i) := by
    unfold mass
    rw [smooth_sum_aux (fun x => (2 : ℝ) ^ (-x)) hit, show -(b i + 1) = -b i - 1 by ring,
        show -(b t - 1) = -b t + 1 by ring, show b i - b t = -b t - -b i by ring,
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    unfold ratio mass at *
    field_simp
    ring
  unfold score
  rw [he, hm, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]
  ring

private theorem strict_bernoulli {a : ℝ} {n : ℕ} (ha : 0 < a) (hne : a ≠ 1) (hn : 2 ≤ n) :
    1 + n * (a - 1) < a ^ n := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) m
    rw [pow_succ, Nat.cast_succ]
    have hsq := mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    nlinarith only [hsq, mul_le_mul_of_nonneg_right h ha.le]

theorem raise_improves (hr : 2 ≤ r) (hn : 2 ≤ l) (h : ratio b i ≤ l) (j : ℕ) :
    score j (l+1) b < score j l (raiseAt b i) := by
  have ha := ratio_gt hr b i
  have hp : 0 < ratio b i := by linarith
  have hq : 1 / ratio b i < 1 := (div_lt_one hp).mpr ha
  rw [raise_ratio hr]
  apply lt_mul_of_one_lt_right (score_pos hr _ _ _)
  rw [one_lt_div hp]
  apply lt_of_le_of_lt _ (strict_bernoulli (a := 2 - 1 / ratio b i)
    (by linarith) (by linarith) hn)
  have he : ratio b i * (1 / ratio b i) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hq.le)]

theorem smooth_improves (hr : 2 ≤ r) (h : b i + 2 ≤ b t)
    (ha : (l : ℝ) ≤ 2 * ratio b i) (j : ℕ) : score j l b < score j l (smooth b i t) := by
  let q := (2 : ℝ) ^ (b i - b t)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1/2 := by
    have hlt : q < (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    norm_num at hlt
    exact hlt
  have hp := ratio_gt hr b i
  have hp' : 0 < ratio b i := by linarith
  let v := (1/2 - q) / ratio b i
  have hv : 0 < v := div_pos (sub_pos.mpr hq') hp'
  have hv' : v < 1 := (div_lt_one hp').mpr (by linarith)
  have he : ratio b i * v = 1/2 - q := by unfold v; field_simp
  have hpow : 2*q < (1 - v) ^ l := by
    by_cases hl : 2 ≤ l
    · apply lt_of_le_of_lt _ (strict_bernoulli (a := 1 - v) (by linarith) (by linarith) hl)
      nlinarith [mul_le_mul_of_nonneg_right ha hv.le]
    · have hl' : (l : ℝ) ≤ 1 := by exact_mod_cast (show l ≤ 1 by omega)
      apply lt_of_lt_of_le _ (one_add_mul_sub_le_pow (show -1 ≤ 1 - v by linarith) l)
      nlinarith [mul_lt_mul_of_pos_right (show (l : ℝ) < 2 * ratio b i by linarith) hv]
  have hinv : (2 : ℝ) ^ (b t - b i - 1) * (2*q) = 1 := by
    unfold q
    rw [← mul_assoc, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show b t - b i - 1 + 1 + (b i - b t) = 0 by ring,
        zpow_zero]
  rw [smooth_ratio hr j l h]
  apply lt_mul_of_one_lt_right (score_pos hr _ _ _)
  exact hinv.symm.trans_lt (mul_lt_mul_of_pos_left hpow (by positivity))

end RB
