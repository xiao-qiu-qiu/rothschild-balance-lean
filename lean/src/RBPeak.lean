import RBConcave
import RBAdjacent
import Mathlib.Data.Finset.Max

open Finset
namespace RB

variable {r j : ℕ}

private theorem after_drop (hr : 2 ≤ r) (hj : j < r) {p m : ℕ}
    (hd : f r j (p+1) < f r j p) (hpm : p < m) (hm : m ≤ r) :
    f r j m < f r j p := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  suffices f r j (u+1) < f r j u ∧ f r j (u+1) < f r j p from this.2
  have hp : p ≤ u := by omega
  clear hpm
  induction u, hp using Nat.le_induction with
  | base => exact ⟨hd, hd⟩
  | succ u _ ih =>
    obtain ⟨hs, hp⟩ := ih (by omega)
    have hc := f_concave hr hj (show u + 2 ≤ r by omega)
    have hl : f r j (u+2) < f r j (u+1) := by
      apply lt_of_mul_lt_mul_left _ (f_pos hr hj u).le
      rw [sq] at hc
      exact hc.trans (mul_lt_mul_of_pos_right hs (f_pos hr hj (u+1)))
    exact ⟨hl, hl.trans hp⟩

def Peak (r j p : ℕ) : Prop :=
  2 ≤ p ∧ p ≤ r ∧ ∀ m, m ≤ r → m ≠ p → f r j m < f r j p

theorem peak_exists (hr : 2 ≤ r) (hj : j < r) : ∃ p, Peak r j p := by
  obtain ⟨p, hp, hm⟩ := exists_max_image (range (r+1)) (f r j)
    ⟨0, mem_range.mpr (by omega)⟩
  have hp' := mem_range.mp hp
  have maxp (m : ℕ) (h : m ≤ r) := hm m (mem_range.mpr (by omega))
  have h2 : 2 ≤ p := by
    obtain ⟨h₁, h₂⟩ := f_start hr hj
    by_contra h
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · exact h₁.not_ge (maxp 1 (by omega))
    · exact h₂.not_ge (maxp 2 hr)
  refine ⟨p, h2, by omega, fun m hmr hne => ?_⟩
  rcases hne.lt_or_gt with h | h
  · refine lt_of_le_of_ne (maxp m hmr) fun he => ?_
    have hd := (maxp (m+1) (by omega)).trans_eq he.symm
    have hs := lt_of_le_of_ne hd (f_adj_ne hr hj).symm
    exact (after_drop hr hj hs h (by omega)).ne he.symm
  · have hd := lt_of_le_of_ne (maxp (p+1) (by omega)) (f_adj_ne hr hj).symm
    exact after_drop hr hj hd h hmr

end RB
