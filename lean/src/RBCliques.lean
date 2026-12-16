import RBGraphDefs
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace RB

section Multipartite

variable {ι V : Type*} {m : ι → ℕ} {G : SimpleGraph V}

/-- A clique is maximal exactly when it contains one vertex from each part. -/
theorem maximal_isClique_iff_one_per_part
    (e : ((i : ι) × Fin (m i)) ≃ V)
    (hadj : ∀ u v, G.Adj (e u) (e v) ↔ u.1 ≠ v.1)
    (hm : ∀ i, 0 < m i) (s : Set V) :
    Maximal G.IsClique s ↔ ∀ i, ∃! x : Fin (m i), e ⟨i, x⟩ ∈ s := by
  have same_part {t : Set V} (ht : G.IsClique t) {i : ι} {x y : Fin (m i)}
      (hx : e ⟨i, x⟩ ∈ t) (hy : e ⟨i, y⟩ ∈ t) : x = y := by
    apply sigma_mk_injective (β := fun j => Fin (m j)) (i := i)
    apply e.injective
    by_contra hne
    exact (hadj _ _).mp (ht hx hy hne) rfl
  rw [SimpleGraph.isMaximalClique_iff]
  constructor
  · rintro ⟨hs, hmax⟩ i
    have hex : ∃ x : Fin (m i), e ⟨i, x⟩ ∈ s := by
      by_contra h
      let x : Fin (m i) := ⟨0, hm i⟩
      have hins : G.IsClique (insert (e ⟨i, x⟩) s) := by
        apply hs.insert
        intro v hv _
        obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective v
        apply (hadj _ _).mpr
        change i ≠ j
        rintro rfl
        exact h ⟨y, hv⟩
      exact h ⟨x, hmax _ hins (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun _ hy => same_part hs hy hx⟩
  · intro h
    constructor
    · intro u hu v hv hne
      obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective u
      obtain ⟨⟨j, y⟩, rfl⟩ := e.surjective v
      apply (hadj _ _).mpr
      change i ≠ j
      rintro rfl
      exact hne (congrArg (fun z : Fin (m i) => e ⟨i, z⟩) ((h i).unique hu hv))
    · intro t ht hst v hv
      obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective v
      obtain ⟨y, hy, _⟩ := h i
      rwa [same_part ht hv (hst hy)]

/-- Maximal cliques of a complete multipartite graph are counted by independent
choices of a vertex in each nonempty part. -/
theorem card_maximal_cliques [Fintype ι]
    (e : ((i : ι) × Fin (m i)) ≃ V)
    (hadj : ∀ u v, G.Adj (e u) (e v) ↔ u.1 ≠ v.1)
    (hm : ∀ i, 0 < m i) :
    Nat.card {s : Set V // Maximal G.IsClique s} = ∏ i, m i := by
  let selected (f : ∀ i, Fin (m i)) : Set V :=
    {v | (e.symm v).2 = f (e.symm v).1}
  have mem (f : ∀ i, Fin (m i)) (i : ι) (x : Fin (m i)) :
      e ⟨i, x⟩ ∈ selected f ↔ x = f i := by
    simp only [selected, Set.mem_ofPred_eq]
    rw [e.symm_apply_apply]
  let pick : (∀ i, Fin (m i)) → {s : Set V // Maximal G.IsClique s} := fun f =>
    ⟨selected f, by
      apply (maximal_isClique_iff_one_per_part e hadj hm _).mpr
      exact fun i => ⟨f i, (mem f i _).mpr rfl, fun x => (mem f i x).mp⟩⟩
  have hbij : Function.Bijective pick := by
    constructor
    · intro f g h
      have he : selected f = selected g := congrArg Subtype.val h
      funext i
      exact (mem g i _).mp (he ▸ (mem f i _).mpr rfl)
    · rintro ⟨s, hs⟩
      have h := (maximal_isClique_iff_one_per_part e hadj hm s).mp hs
      let f (i : ι) := Classical.choose (h i).exists
      have hf (i : ι) : e ⟨i, f i⟩ ∈ s := Classical.choose_spec (h i).exists
      refine ⟨f, Subtype.ext ?_⟩
      change selected f = s
      ext v
      obtain ⟨⟨i, x⟩, rfl⟩ := e.surjective v
      rw [mem]
      exact ⟨fun hxi => hxi.symm ▸ hf i, fun hx => (h i).unique hx (hf i)⟩
  rw [← Nat.card_eq_of_bijective pick hbij, Nat.card_pi]
  simp only [Nat.card_fin]

end Multipartite

private def modelPartSize {r : ℕ} (l : ℕ) (m : Fin r → ℕ) : Option (Fin r) → ℕ
  | none => l
  | some i => m i

private def modelPartsEquiv {r : ℕ} (l : ℕ) (m : Fin r → ℕ) :
    ((i : Option (Fin r)) × Fin (modelPartSize l m i)) ≃
      (Fin l ⊕ ((i : Fin r) × Fin (m i))) where
  toFun
    | ⟨none, x⟩ => .inl x
    | ⟨some i, x⟩ => .inr ⟨i, x⟩
  invFun
    | .inl x => ⟨none, x⟩
    | .inr ⟨i, x⟩ => ⟨some i, x⟩
  left_inv := by rintro ⟨_ | i, x⟩ <;> rfl
  right_inv := by rintro (x | ⟨i, x⟩) <;> rfl

theorem IsModel.card_maximal_cliques {r n l : ℕ} {G : SimpleGraph (Fin n)} {m : Fin r → ℕ}
    (hg : IsModel G l m) (hl : 0 < l) (hm : ∀ i, 0 < m i) :
    Nat.card {s : Set (Fin n) // Maximal G.IsClique s} = l * ∏ i, m i := by
  obtain ⟨e, hadj⟩ := hg
  have hpos : ∀ i, 0 < modelPartSize l m i := by
    rintro (_ | i)
    · exact hl
    · exact hm i
  have h := RB.card_maximal_cliques (G := G) ((modelPartsEquiv l m).trans e)
    (by
      rintro ⟨_ | i, x⟩ ⟨_ | j, y⟩ <;> rw [Equiv.trans_apply, Equiv.trans_apply, hadj] <;> rfl)
    hpos
  rw [Fintype.prod_option] at h
  exact h

end RB
