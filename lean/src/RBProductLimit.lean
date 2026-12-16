import RBDefs
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology Finset

namespace RB

private lemma product_step (x p : ℝ) :
    1 - (1 - x) * p = x + (1 - x) * (1 - p) := by
  ring

private lemma offset_decay (a : ℤ) :
    Tendsto (fun q : ℕ => (2 : ℝ) ^ (-((q : ℤ) + a))) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  have h' := h.mul_const ((2 : ℝ) ^ (-a))
  rw [zero_mul] at h'
  refine h'.congr fun q => ?_
  rw [show -((q : ℤ) + a) = -(q : ℤ) + -a by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg (2 : ℝ) (q : ℤ), zpow_natCast, inv_pow]

theorem product_limit {r : ℕ} (b : Fin r → ℤ) :
    Tendsto (fun q : ℕ => ((2 : ℝ) ^ q) *
      (1 - ∏ i, (1 - (2 : ℝ) ^ (-((q : ℤ) + b i))))) atTop (𝓝 (mass b)) := by
  unfold mass
  generalize (univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi, product_step]
    have h := (tendsto_const_nhds (x := (2 : ℝ) ^ (-b i))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (offset_decay (b i))).mul ih)
    simp only [sub_zero, one_mul] at h
    refine h.congr fun q => ?_
    have hscale : (2 : ℝ) ^ q * 2 ^ (-((q : ℤ) + b i)) = 2 ^ (-b i) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    rw [mul_add, hscale, mul_left_comm ((2 : ℝ) ^ q)]

theorem product_bounds {r : ℕ} (m : Fin r → ℕ) :
    0 ≤ 1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ))) ∧
    1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ))) ≤ ∑ i, (2 : ℝ) ^ (-(m i : ℤ)) := by
  generalize (univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, product_step]
    have hx : 0 ≤ (2 : ℝ) ^ (-(m i : ℤ)) := by positivity
    have hx' : (2 : ℝ) ^ (-(m i : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    exact ⟨add_nonneg hx (mul_nonneg (sub_nonneg.mpr hx') ih.1),
      add_le_add le_rfl ((mul_le_of_le_one_left ih.1 (sub_le_self _ hx)).trans ih.2)⟩

end RB
