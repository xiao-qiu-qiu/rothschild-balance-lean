import RBEdges
import RBGap

open Finset
noncomputable section
namespace RB

variable {r j q p l : ℕ} {m : Fin r → ℕ} {b : Fin r → ℤ}

/-- Edge count of the balanced `r`-partite graph on `r*q+j` vertices. -/
def turan (r j q : ℕ) : ℤ :=
  (((r : ℤ) * q + j) ^ 2 - ((r : ℤ) * q ^ 2 + 2 * q * j + j)) / 2

def offsets (q : ℕ) (m : Fin r → ℕ) (i : Fin r) : ℤ := (m i : ℤ) - q

def parts (q : ℕ) (b : Fin r → ℤ) (i : Fin r) : ℕ := ((q : ℤ) + b i).toNat

def weight (l : ℕ) (m : Fin r → ℕ) : ℝ :=
  (2 : ℝ) ^ edges l m * (∑ i, (2 : ℝ) ^ (-(m i : ℤ))) ^ l

def stars (l : ℕ) (m : Fin r → ℕ) : ℝ :=
  (2 : ℝ) ^ edges l m * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) ^ l

theorem offsets_sum_iff :
    (∑ i, offsets q m i) + (l : ℤ) = j ↔ (∑ i, m i) + l = r*q + j := by
  unfold offsets
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, ← Nat.cast_mul]
  omega

theorem offsets_balanced_iff :
    Balanced (offsets q m) ↔ ∀ i t, m i ≤ m t + 1 := by
  simp only [Balanced, offsets]
  constructor <;> intro h i t <;> have := h i t <;> omega

theorem parts_cast (h : ∀ i, 0 ≤ (q : ℤ) + b i) (i : Fin r) :
    (parts q b i : ℤ) = (q : ℤ) + b i := Int.toNat_of_nonneg (h i)

theorem offsets_parts (h : ∀ i, 0 ≤ (q : ℤ) + b i) : offsets q (parts q b) = b := by
  funext i
  rw [offsets, parts_cast h]
  ring

theorem lift_balanced (hr : 2 ≤ r) (hj : j < r) (hp : p ≤ r)
    (hs : (∑ i, b i) + (p : ℤ) = j) (hb : Balanced b) (hq : 1 ≤ q) :
    (∑ i, parts q b i) + p = r*q+j ∧ offsets q (parts q b) = b ∧
    (∀ i, q - 1 ≤ parts q b i) ∧ ∀ i t, parts q b i ≤ parts q b t + 1 := by
  have hv := balanced_bounds hr hj hp hs hb
  have h := offsets_parts (b := b) (q := q) (fun i => by have := hv i; omega)
  refine ⟨offsets_sum_iff.mp (by rwa [h]), h, fun i => ?_, ?_⟩
  · have := hv i
    unfold parts
    omega
  · exact (offsets_balanced_iff (q := q)).mp (by rwa [h])

theorem sizes_perm (hr : 2 ≤ r) (hj : j < r) (hp : p ≤ r)
    {d : Fin r → ℕ} (hs : (∑ i, m i) + p = r*q+j) (ht : (∑ i, d i) + p = r*q+j)
    (hm : ∀ i t, m i ≤ m t + 1) (hd : ∀ i t, d i ≤ d t + 1) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, d i = m (σ i) := by
  obtain ⟨σ, hσ⟩ := balanced_perm hr hj hp (offsets_sum_iff.mpr hs)
    (offsets_sum_iff.mpr ht) (offsets_balanced_iff.mpr hm) (offsets_balanced_iff.mpr hd)
  refine ⟨σ, fun i => ?_⟩
  have := hσ i
  unfold offsets at this
  omega

theorem edge_shift (hs : (∑ i, m i) + l = r*q+j) :
    (edges l m : ℤ) - turan r j q = exponent j l (offsets q m) + (q : ℤ) * l := by
  have htotal : (∑ i, (m i : ℤ)) + (l : ℤ) = (r : ℤ)*q + j := by exact_mod_cast hs
  have hsq : (∑ i, offsets q m i ^ 2) =
      (∑ i, (m i : ℤ) ^ 2) - 2 * q * (∑ i, (m i : ℤ)) + (r : ℤ) * q ^ 2 := by
    simp only [offsets, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sum]
    congr 1
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have he := twice_edges l m
  rw [htotal] at he
  have ho := exponent_exact (offsets_sum_iff.mpr hs)
  rw [hsq] at ho
  have hid : ((r : ℤ) * q + j) ^ 2 - ((r : ℤ) * q ^ 2 + 2 * q * j + j) =
      2 * ((edges l m : ℤ) - exponent j l (offsets q m) - (q : ℤ) * l) := by
    linarith only [he, ho, congrArg (fun z : ℤ => (q : ℤ) * z) htotal]
  unfold turan
  rw [hid]
  omega

theorem scale (hs : (∑ i, m i) + l = r*q+j) (x : ℝ) :
    (2 : ℝ) ^ edges l m * x ^ l / 2 ^ turan r j q =
      (2 : ℝ) ^ exponent j l (offsets q m) * ((2 : ℝ) ^ q * x) ^ l := by
  rw [mul_div_right_comm, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
      edge_shift hs, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_natCast,
      zpow_natCast, mul_pow, mul_assoc]

theorem weight_scale (hs : (∑ i, m i) + l = r*q+j) :
    weight l m / 2 ^ turan r j q = score j l (offsets q m) := by
  rw [weight, scale hs, score, mass, mul_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), offsets]
  congr 1
  ring

theorem weight_optimum (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p)
    (hs : (∑ i, m i) + l = r*q+j) :
    weight l m / 2 ^ turan r j q ≤ f r j p ∧
    (weight l m / 2 ^ turan r j q = f r j p ↔ l = p ∧ ∀ i t, m i ≤ m t + 1) := by
  rw [weight_scale hs, ← offsets_balanced_iff (q := q)]
  exact score_optimum hr hj hp (offsets_sum_iff.mpr hs)

end RB
