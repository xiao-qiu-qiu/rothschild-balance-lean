import RBDefs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Int.Parity

namespace RB

open Finset

def edges {r : ℕ} (l : ℕ) (m : Fin r → ℕ) : ℕ :=
  (∑ p : {p : Fin r × Fin r // p.1 < p.2}, m p.val.1 * m p.val.2) + l * ∑ i, m i

-- The two strict triangles have the same sum by swapping the indices.
private theorem sq_sum_parts {r : ℕ} (w : Fin r → ℤ) :
    (∑ i, w i) ^ 2 =
      2 * (∑ p : {p : Fin r × Fin r // p.1 < p.2}, w p.val.1 * w p.val.2) +
        ∑ i, w i ^ 2 := by
  let upper (i j : Fin r) := if i < j then w i * w j else 0
  have hupper : (∑ p : {p : Fin r × Fin r // p.1 < p.2}, w p.val.1 * w p.val.2) =
      ∑ i, ∑ j, upper i j := by
    rw [← sum_subtype (p := fun p : Fin r × Fin r => p.1 < p.2)
      (univ.filter fun p => p.1 < p.2) (by simp) (fun p => w p.1 * w p.2),
      sum_filter, Fintype.sum_prod_type]
  have hsplit (i j : Fin r) :
      w i * w j = upper i j + upper j i + (if j = i then w i ^ 2 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [upper, h, h.not_gt, h.ne']
    · simp [upper, sq]
    · simp [upper, h, h.not_gt, h.ne, mul_comm]
  have hswap : (∑ i, ∑ j, upper j i) = ∑ i, ∑ j, upper i j := sum_comm
  rw [sq, sum_mul_sum, hupper, two_mul]
  simp [hsplit, sum_add_distrib, hswap]

theorem twice_edges {r : ℕ} (l : ℕ) (m : Fin r → ℕ) :
    2 * (edges l m : ℤ) =
      ((∑ i, (m i : ℤ)) + l) ^ 2 - (l : ℤ) ^ 2 - ∑ i, (m i : ℤ) ^ 2 := by
  unfold edges
  push_cast
  rw [add_sq, sq_sum_parts (fun i => (m i : ℤ))]
  ring

theorem exponent_exact {r j l : ℕ} {b : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) :
    2 * exponent j l b = (j : ℤ) - (l : ℤ) ^ 2 - ∑ i, b i ^ 2 := by
  have heven (x : ℤ) : 2 ∣ x - x ^ 2 := by
    rw [show x - x ^ 2 = -(x * (x - 1)) by ring, dvd_neg]
    exact even_iff_two_dvd.mp (Int.even_mul_pred_self x)
  apply Int.mul_ediv_cancel'
  rw [show (j : ℤ) - (l : ℤ) ^ 2 - ∑ i, b i ^ 2 =
      (∑ i, (b i - b i ^ 2)) + ((l : ℤ) - (l : ℤ) ^ 2) by
    rw [← hs, sum_sub_distrib]
    ring]
  exact dvd_add (dvd_sum fun i _ => heven (b i)) (heven l)

end RB
