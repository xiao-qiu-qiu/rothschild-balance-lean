import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace RB

/-- Undefined precisely off the graph. The two colours are `false` and `true`. -/
def valid {V : Type} (r : ℕ) (G : SimpleGraph V) (c : V → V → Option Bool) : Prop :=
  (∀ u v, c u v = c v u) ∧ (∀ u v, c u v ≠ none ↔ G.Adj u v) ∧
  (¬ ∃ w : Fin (r+2) → V, ∀ a d, a ≠ d → c (w a) (w d) = some false) ∧
  (¬ ∃ w : Fin (r+1) → V, ∀ a d, a ≠ d → c (w a) (w d) = some true)

def count {V : Type} (r : ℕ) (G : SimpleGraph V) : ℕ :=
  Nat.card {c : V → V → Option Bool // valid r G c}

def best (r n : ℕ) : ℕ := ⨆ G : SimpleGraph (Fin n), count r G

theorem count_le_best {r n : ℕ} (G : SimpleGraph (Fin n)) : count r G ≤ best r n :=
  le_ciSup (Set.finite_range (fun H : SimpleGraph (Fin n) => count r H)).bddAbove G

theorem best_attained (r n : ℕ) : ∃ G : SimpleGraph (Fin n), count r G = best r n :=
  exists_eq_ciSup_of_finite (f := fun H : SimpleGraph (Fin n) => count r H)

def IsModel {r n : ℕ} (G : SimpleGraph (Fin n)) (l : ℕ) (m : Fin r → ℕ) : Prop :=
  let part : Fin l ⊕ ((i : Fin r) × Fin (m i)) → Option (Fin r) :=
    Sum.elim (fun _ => none) (fun u => some u.1)
  ∃ e : (Fin l ⊕ ((i : Fin r) × Fin (m i))) ≃ Fin n,
    ∀ u v, G.Adj (e u) (e v) ↔ part u ≠ part v

end RB
