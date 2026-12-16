import RBResidues
import RBGraphTheorems
import RBCliques

/-!
Public results on offsets and their two local transformations are in `RBInteger`.
`RBResidues` gives the unconditional product-count maximum and its limit.
`RBGraphTheorems` treats the maximum over graphs and states the stability input.
-/

namespace RothschildBalance

/-- Maximal clique count in the same multipartite model used by the stability interface. -/
theorem model_cliques {r n l : ℕ} (G : SimpleGraph (Fin n)) (m : Fin r → ℕ)
    (hl : 0 < l) (hm : ∀ i, 0 < m i) :
    let part : Fin l ⊕ ((i : Fin r) × Fin (m i)) → Option (Fin r) :=
      Sum.elim (fun _ => none) (fun u => some u.1)
    (∃ e : (Fin l ⊕ ((i : Fin r) × Fin (m i))) ≃ Fin n,
      ∀ u v, G.Adj (e u) (e v) ↔ part u ≠ part v) →
    Nat.card {s : Set (Fin n) // Maximal G.IsClique s} = l * ∏ i, m i :=
  fun hg => RB.IsModel.card_maximal_cliques hg hl hm

end RothschildBalance
