import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace RB

def tri (l : ℕ) : ℤ := (Nat.choose (l + 1) 2 : ℤ)

theorem tri_step (n : ℕ) : tri (n + 1) = tri n + (n + 1 : ℕ) := by
  unfold tri
  rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right, Nat.cast_add, add_comm]

def f (r j l : ℕ) : ℝ :=
  if l ≤ j then (2 : ℝ) ^ (-tri l) * (2 * (r : ℝ) - j + l) ^ l
  else (2 : ℝ) ^ ((j : ℤ) - tri l) * ((r : ℝ) + l - j) ^ l

-- The two expressions agree at the junction.
theorem f_right {r j l : ℕ} (h : j ≤ l) :
    f r j l = (2 : ℝ) ^ ((j : ℤ) - tri l) * ((r : ℝ) + l - j) ^ l := by
  unfold f
  split
  · obtain rfl : l = j := by omega
    rw [sub_add_cancel, add_sub_cancel_right, mul_pow, sub_eq_add_neg,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    ring
  · rfl

def mass {r : ℕ} (b : Fin r → ℤ) : ℝ := ∑ i, (2 : ℝ) ^ (-b i)

def exponent {r : ℕ} (j l : ℕ) (b : Fin r → ℤ) : ℤ :=
  ((j : ℤ) - (l : ℤ) ^ 2 - ∑ i, b i ^ 2) / 2

def score {r : ℕ} (j l : ℕ) (b : Fin r → ℤ) : ℝ :=
  (2 : ℝ) ^ exponent j l b * mass b ^ l

def Balanced {r : ℕ} (b : Fin r → ℤ) : Prop := ∀ i t, b i ≤ b t + 1

end RB
