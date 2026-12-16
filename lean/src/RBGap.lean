import RBDescent
import RBPeak
import RBBalanced
import Mathlib.Data.Fintype.Pi

open Finset
noncomputable section
namespace RB

variable {r j p : ℕ}

/-- Only terminals and their immediate predecessors need to be checked for a gap. -/
private theorem box_gap (hr : 2 ≤ r) (hj : j < r) (p : ℕ) :
    ∃ a : ℝ, 0 ≤ a ∧ a < f r j p ∧ ∀ (l : ℕ) (b : Fin r → ℤ), l ≤ r + 1 →
      (∀ i, -2 ≤ b i ∧ b i ≤ 2) → score j l b < f r j p → score j l b ≤ a := by
  classical
  let vals := (range (r+2) ×ˢ (univ : Finset (Fin r → Fin 5))).image fun v =>
    score j v.1 (fun i => ((v.2 i).val : ℤ) - 2)
  let T := (insert 0 vals).filter (· < f r j p)
  have h0 : 0 ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, f_pos hr hj p⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image T id ⟨0, h0⟩
  refine ⟨a, hmax 0 h0, (mem_filter.mp ha).2, fun l b hl hb hlt => ?_⟩
  apply hmax (score j l b)
  refine mem_filter.mpr ⟨mem_insert_of_mem ?_, hlt⟩
  let v : Fin r → Fin 5 := fun i => ⟨(b i + 2).toNat, by have := hb i; omega⟩
  have hrepr : (fun i => ((v i).val : ℤ) - 2) = b := by
    funext i
    have := hb i
    change ((b i + 2).toNat : ℤ) - 2 = b i
    omega
  refine mem_image.mpr ⟨(l,v), mem_product.mpr ⟨mem_range.mpr (by omega), mem_univ _⟩, ?_⟩
  exact congrArg (score j l) hrepr

/-- Uniform separation for the full (infinite) set of feasible integer offsets. -/
theorem score_gap (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p) :
    ∃ a : ℝ, 0 ≤ a ∧ a < f r j p ∧ ∀ (l : ℕ) (b : Fin r → ℤ),
      (∑ i, b i) + (l : ℤ) = j → (l = p ∧ Balanced b) ∨ score j l b ≤ a := by
  obtain ⟨a, h0, ha, bound⟩ := box_gap hr hj p
  refine ⟨a, h0, ha, fun l b hs =>
    descent hr (fun n c => (n = p ∧ Balanced c) ∨ score j n c ≤ a) ?_ ?_ hs⟩
  · intro n c hc hn hbal
    by_cases h : n = p
    · exact Or.inl ⟨h, hbal⟩
    refine Or.inr (bound n c (by omega) (fun i => ?_) ?_)
    · have := balanced_bounds hr hj hn hc hbal i
      omega
    · rw [score_balanced hr hj hn hc hbal]
      exact hp.2.2 n hn h
  · intro m d n c hc hlt hm near ih
    right
    rcases ih with ⟨rfl, hbal⟩ | hle
    · have hn := hp.2.1
      refine bound m d (by omega) (fun i => ?_) ?_
      · have := balanced_bounds hr hj hn hc hbal i
        have := near i
        omega
      · exact hlt.trans_eq (score_balanced hr hj hn hc hbal)
    · exact hlt.le.trans hle

theorem score_optimum (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p)
    {l : ℕ} {b : Fin r → ℤ} (hs : (∑ i, b i) + (l : ℤ) = j) :
    score j l b ≤ f r j p ∧ (score j l b = f r j p ↔ l = p ∧ Balanced b) := by
  obtain ⟨a, _, ha, hgap⟩ := score_gap hr hj hp
  rcases hgap l b hs with ⟨rfl, hb⟩ | hle
  · exact ⟨(score_balanced hr hj hp.2.1 hs hb).le,
      iff_of_true (score_balanced hr hj hp.2.1 hs hb) ⟨rfl, hb⟩⟩
  · refine ⟨hle.trans ha.le, ⟨fun h => ((hle.trans_lt ha).ne h).elim, ?_⟩⟩
    rintro ⟨rfl, hb⟩
    exact score_balanced hr hj hp.2.1 hs hb

end RB
