import RBGraphDefs

namespace RB

theorem model_size {r n l : ℕ} {G : SimpleGraph (Fin n)} {m : Fin r → ℕ}
    (hg : IsModel G l m) : (∑ i, m i) + l = n := by
  obtain ⟨e, _⟩ := hg
  rw [add_comm]
  simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e

theorem model_iso {r n l : ℕ} {G H : SimpleGraph (Fin n)} {m d : Fin r → ℕ}
    (hg : IsModel G l m) (hh : IsModel H l d)
    (h : ∃ σ : Equiv.Perm (Fin r), ∀ i, d i = m (σ i)) : Nonempty (G ≃g H) := by
  obtain ⟨eg, ag⟩ := hg
  obtain ⟨eh, ah⟩ := hh
  obtain ⟨σ, hσ⟩ := h
  -- The given permutation sends part i of H to part σ i of G.
  let e : (Fin l ⊕ ((i : Fin r) × Fin (d i))) ≃ (Fin l ⊕ ((i : Fin r) × Fin (m i))) :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongr σ fun i => Equiv.cast (congrArg Fin (hσ i)))
  refine ⟨(show H ≃g G from ⟨eh.symm.trans (e.trans eg), ?_⟩).symm⟩
  intro x y
  obtain ⟨u, rfl⟩ := eh.surjective x
  obtain ⟨v, rfl⟩ := eh.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, ag, ah]
  cases u <;> cases v <;> simp [e, Equiv.sigmaCongr]

end RB
