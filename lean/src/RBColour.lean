import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-!
Exact counting and clique exclusion for the small-vertex star condition.
`false` is colour 1 and `true` is colour 2. Each small vertex may have
several all-false blocks. No choice of a witnessing block is part of the code.
-/

namespace RB

open Finset

variable {r : ℕ}

private theorem card_complement_real {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Fintype.card {a // ¬ p a} : ℝ) = Fintype.card α - (Fintype.card {a // p a} : ℝ) := by
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le p)]

private theorem nonzero_block_count (n : ℕ) :
    (Fintype.card {s : Fin n → Bool // s ≠ fun _ => false} : ℝ) =
      2 ^ n * (1 - (2 : ℝ) ^ (-(n : ℤ))) := by
  rw [card_complement_real (fun s : Fin n → Bool => s = fun _ => false),
    Fintype.card_subtype_eq, Fintype.card_pi_const, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, zpow_neg, zpow_natCast,
    mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]

private theorem single_star_count (m : Fin r → ℕ) :
    (Fintype.card {s : (i : Fin r) → Fin (m i) → Bool // ∃ i, ∀ y, s i y = false} : ℝ) =
      2 ^ (∑ i, m i) * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) := by
  let bad := fun s : (i : Fin r) → Fin (m i) → Bool => ∀ i, s i ≠ fun _ => false
  have good : {s : (i : Fin r) → Fin (m i) → Bool // ∃ i, ∀ y, s i y = false} ≃
      {s // ¬ bad s} := Equiv.subtypeEquivRight fun s => by
    simp only [bad, not_forall, ne_eq, not_not]
    simp only [funext_iff]
  have blocks : {s // bad s} ≃ ((i : Fin r) → {v : Fin (m i) → Bool // v ≠ fun _ => false}) :=
    Equiv.subtypePiEquivPi (p := fun _ v => v ≠ fun _ => false)
  rw [Fintype.card_congr good, card_complement_real bad, Fintype.card_congr blocks,
    Fintype.card_pi, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
  simp only [Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    nonzero_block_count, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [mul_sub, mul_one]

private theorem count_with_free_edges (m : Fin r → ℕ) (l : ℕ)
    (Edge : Type) [Fintype Edge] [DecidableEq Edge] :
    (Fintype.card {c : (Edge → Bool) × (Fin l → (i : Fin r) → Fin (m i) → Bool) //
      ∀ x, ∃ i, ∀ y, c.2 x i y = false} : ℝ) =
      2 ^ (Fintype.card Edge + l * ∑ i, m i) *
        (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) ^ l := by
  let Star := (i : Fin r) → Fin (m i) → Bool
  let good := fun s : Star => ∃ i, ∀ y, s i y = false
  let split : {c : (Edge → Bool) × (Fin l → Star) // ∀ x, good (c.2 x)} ≃
      (Edge → Bool) × (Fin l → {s // good s}) :=
    { toFun := fun c => (c.val.1, fun x => ⟨c.val.2 x, c.property x⟩)
      invFun := fun c => ⟨(c.1, fun x => (c.2 x).val), fun x => (c.2 x).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_pi_const, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow,
    single_star_count, mul_pow, ← pow_mul, Nat.mul_comm _ l, pow_add, mul_assoc]

/-- Exact count with `E` freely coloured edges between the large parts. -/
theorem starColouring_count (m : Fin r → ℕ) (l E : ℕ) :
    (Fintype.card {c : (Fin E → Bool) × (Fin l → (i : Fin r) → Fin (m i) → Bool) //
      ∀ x, ∃ i, ∀ y, c.2 x i y = false} : ℝ) =
      2 ^ (E + l * ∑ i, m i) * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) ^ l := by
  simpa only [Fintype.card_fin] using count_with_free_edges m l (Fin E)

/-- A large-large edge consists of an increasing pair of parts and one vertex in each. -/
theorem multipartite_star_count (m : Fin r → ℕ) (l : ℕ) :
    let P := {p : Fin r × Fin r // p.1 < p.2}
    let Edge := (p : P) × Fin (m p.val.1) × Fin (m p.val.2)
    let E := ∑ p : P, m p.val.1 * m p.val.2
    (Fintype.card {c : (Edge → Bool) × (Fin l → (i : Fin r) → Fin (m i) → Bool) //
      ∀ x, ∃ i, ∀ y, c.2 x i y = false} : ℝ) =
      2 ^ (E + l * ∑ i, m i) * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) ^ l := by
  intro P Edge E
  rw [count_with_free_edges]
  simp only [Edge, E, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]

/-- The same codes avoid a colour-1 `K_{r+2}` and a colour-2 `K_{r+1}`.
`none` is a nonedge. A monochromatic clique lists vertices with the prescribed
colour on every pair of distinct indices, which also rules out repetitions. -/
theorem multipartite_star_valid (m : Fin r → ℕ) (l : ℕ) :
    let P := {p : Fin r × Fin r // p.1 < p.2}
    let Edge := (p : P) × Fin (m p.val.1) × Fin (m p.val.2)
    ∀ c : (Edge → Bool) × (Fin l → (i : Fin r) → Fin (m i) → Bool),
    (∀ x, ∃ i, ∀ y, c.2 x i y = false) →
    let Large := (i : Fin r) × Fin (m i)
    let V := Fin l ⊕ Large
    let between : Large → Large → Option Bool := fun u v =>
      if h : u.1 < v.1 then some (c.1 ⟨⟨(u.1, v.1), h⟩, u.2, v.2⟩)
      else if h : v.1 < u.1 then some (c.1 ⟨⟨(v.1, u.1), h⟩, v.2, u.2⟩)
      else none
    let edge : V → V → Option Bool := Sum.elim
      (fun x => Sum.elim (fun _ => none) (fun v => some (c.2 x v.1 v.2)))
      (fun u => Sum.elim (fun x => some (c.2 x u.1 u.2)) (between u))
    let clique := fun (n : ℕ) (b : Bool) =>
      ∃ v : Fin n → V, ∀ a d, a ≠ d → edge (v a) (v d) = some b
    ¬ clique (r + 2) false ∧ ¬ clique (r + 1) true := by
  intro P Edge c hstar Large V between edge clique
  let part : V → Option (Fin r) := Sum.elim (fun _ => none) (fun u => some u.1)
  have same (u v : V) (h : part u = part v) : edge u v = none := by
    rcases u with x | ⟨i, y⟩ <;> rcases v with z | ⟨j, w⟩
    · rfl
    · cases h
    · cases h
    · have e : i = j := Option.some.inj h
      subst j
      simp [edge, between]
  have inj {n : ℕ} {b : Bool} (v : Fin n → V)
      (hv : ∀ a d, a ≠ d → edge (v a) (v d) = some b) :
      Function.Injective (part ∘ v) := by
    intro a d had
    by_contra hne
    have h := hv a d hne
    rw [same _ _ had] at h
    contradiction
  constructor
  · rintro ⟨v, hv⟩
    have h := Fintype.card_le_of_injective _ (inj v hv)
    simp only [Fintype.card_fin, Fintype.card_option] at h
    omega
  · rintro ⟨v, hv⟩
    -- A clique meeting `r + 1` parts is a transversal.
    have onto : Function.Surjective (part ∘ v) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj v hv, by simp⟩).2
    obtain ⟨a, ha⟩ := onto none
    obtain ⟨x, hx⟩ : ∃ x, v a = Sum.inl x := by
      change part (v a) = none at ha
      cases h : v a with
      | inl x => exact ⟨x, rfl⟩
      | inr u => rw [h] at ha; cases ha
    obtain ⟨i, hi⟩ := hstar x
    obtain ⟨d, hd⟩ := onto (some i)
    have had : a ≠ d := by
      rintro rfl
      rw [ha] at hd
      contradiction
    obtain ⟨y, hy⟩ : ∃ y, v d = Sum.inr ⟨i, y⟩ := by
      change part (v d) = some i at hd
      cases h : v d with
      | inl z => rw [h] at hd; cases hd
      | inr u =>
        rw [h] at hd
        have e : u.1 = i := Option.some.inj hd
        subst i
        exact ⟨u.2, rfl⟩
    have he := hv a d had
    rw [hx, hy] at he
    have ht : c.2 x i y = true := Option.some.inj he
    rw [hi y] at ht
    contradiction

end RB
