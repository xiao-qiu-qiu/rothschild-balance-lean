import RBScale
import RBProductLimit

open Finset Filter Topology
namespace RB

variable {r j q p l : ℕ} {b : Fin r → ℤ} {m d : Fin r → ℕ}

theorem stars_le_weight (l : ℕ) (m : Fin r → ℕ) : stars l m ≤ weight l m := by
  obtain ⟨h0, h1⟩ := product_bounds m
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 l) (by positivity)

theorem stars_perm (l : ℕ) (h : ∃ σ : Equiv.Perm (Fin r), ∀ i, d i = m (σ i)) :
    stars l d = stars l m := by
  obtain ⟨σ, hσ⟩ := h
  have ht := twice_edges l d
  simp only [hσ] at ht
  rw [Equiv.sum_comp σ (fun i => (m i : ℤ)), Equiv.sum_comp σ (fun i => (m i : ℤ) ^ 2),
    ← twice_edges] at ht
  have he : edges l d = edges l m := by omega
  unfold stars
  simp only [he, hσ, Equiv.prod_comp σ (fun i => 1 - (2 : ℝ) ^ (-(m i : ℤ)))]

/-- The exact star subfamily, normalized by the Turán factor, converges to
the offset score along every fixed pattern. Negative offsets are allowed. -/
theorem stars_limit (hs : (∑ i, b i) + (l : ℤ) = j) :
    Tendsto (fun q : ℕ => stars l (parts q b) / 2 ^ turan r j q) atTop
      (𝓝 (score j l b)) := by
  have hpos : ∀ᶠ q : ℕ in atTop, ∀ i, 0 ≤ (q : ℤ) + b i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop (-b i).toNat] with q hq
    omega
  refine ((tendsto_const_nhds (x := (2 : ℝ) ^ exponent j l b)).mul
    ((product_limit b).pow l)).congr' ?_
  filter_upwards [hpos] with q hq
  have ho := offsets_parts hq
  have ht : (∑ i, parts q b i) + l = r*q+j := offsets_sum_iff.mp (by rwa [ho])
  rw [stars, scale ht, ho]
  simp only [parts_cast hq]

theorem optimal_limit (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p)
    (hs : (∑ i, b i) + (p : ℤ) = j) (hb : Balanced b) :
    Tendsto (fun q : ℕ => stars p (parts q b) / 2 ^ turan r j q) atTop
      (𝓝 (f r j p)) := by
  rw [← score_balanced hr hj hp.2.1 hs hb]
  exact stars_limit hs

/-- Even for the exact product count the same vector eventually wins over
all nonnegative part sizes, including patterns that vary with `q`. -/
theorem stars_optimum (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p)
    (hs : (∑ i, b i) + (p : ℤ) = j) (hb : Balanced b) :
    ∀ᶠ q : ℕ in atTop, ∀ (l : ℕ) (m : Fin r → ℕ), (∑ i, m i) + l = r*q+j →
      stars l m ≤ stars p (parts q b) ∧
      (stars l m = stars p (parts q b) ↔ l = p ∧ ∀ i t, m i ≤ m t + 1) := by
  obtain ⟨a, _, ha, hgap⟩ := score_gap hr hj hp
  filter_upwards [eventually_ge_atTop 1, (optimal_limit hr hj hp hs hb).eventually
    (lt_mem_nhds ha)] with q hq hlarge
  intro l m ht
  have hwin (h : l = p ∧ ∀ i t, m i ≤ m t + 1) : stars l m = stars p (parts q b) := by
    rcases h with ⟨rfl, hm⟩
    obtain ⟨hu, _, _, hd⟩ := lift_balanced hr hj hp.2.1 hs hb hq
    exact stars_perm _ (sizes_perm hr hj hp.2.1 hu ht hd hm)
  rcases hgap l (offsets q m) (offsets_sum_iff.mpr ht) with ⟨hl, hm⟩ | hle
  · have h := And.intro hl (offsets_balanced_iff.mp hm)
    exact ⟨(hwin h).le, iff_of_true (hwin h) h⟩
  · have hlt : weight l m < stars p (parts q b) := by
      apply (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ turan r j q)).mp
      rw [weight_scale ht]
      exact hle.trans_lt hlarge
    have hl := (stars_le_weight l m).trans_lt hlt
    exact ⟨hl.le, fun h => (hl.ne h).elim, hwin⟩

end RB
