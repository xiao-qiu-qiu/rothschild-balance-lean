import RBStability
import RBInteger

open RB Filter Topology Finset
namespace RothschildBalance

/-- The lower half of the conjectured asymptotic for the maximum over
all simple graphs, without any stability hypothesis. -/
theorem graph_lower_bound {k j : ℕ} (hk : 3 ≤ k) (hj : j < k-1) :
    let r := k-1
    let F := fun l : ℕ => if l ≤ j then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (j - (l : ℝ))/2)^l
      else (2 : ℝ) ^ ((j : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - j)^l
    let T := fun q : ℕ => (((r : ℤ)*q+j)^2 - ((r : ℤ)*q^2 + 2*q*j+j)) / 2
    let B := fun n : ℕ => ⨆ G : SimpleGraph (Fin n),
      Nat.card {c : Fin n → Fin n → Option Bool //
        (∀ u v, c u v = c v u) ∧ (∀ u v, c u v ≠ none ↔ G.Adj u v) ∧
        (¬ ∃ w : Fin (r+2) → Fin n, ∀ a d, a ≠ d → c (w a) (w d) = some false) ∧
        (¬ ∃ w : Fin (r+1) → Fin n, ∀ a d, a ≠ d → c (w a) (w d) = some true)}
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ r ∧ (∀ l, l ≤ r → l ≠ p → F l < F p) ∧
      ∀ a : ℝ, a < F p → ∀ᶠ q : ℕ in atTop, a < (B (r*q+j) : ℝ) / 2 ^ T q := by
  intro r F T B
  have hr : 2 ≤ r := by unfold r; omega
  have he : F = f r j := formula_eq r j
  rw [he]
  obtain ⟨p, hp⟩ := peak_exists hr hj
  exact ⟨p, hp.1, hp.2.1, hp.2.2, best_lower hr hj hp⟩

/-- Stability interface. The premise is a model for every maximizer with
the perfect-colouring upper estimate to any fixed multiplicative accuracy. -/
theorem stability_interface {k j : ℕ} (hk : 3 ≤ k) (hj : j < k-1) :
    let r := k-1
    let F := fun l : ℕ => if l ≤ j then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (j - (l : ℝ))/2)^l
      else (2 : ℝ) ^ ((j : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - j)^l
    let T := fun q : ℕ => (((r : ℤ)*q+j)^2 - ((r : ℤ)*q^2 + 2*q*j+j)) / 2
    let A := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
      Nat.card {c : Fin n → Fin n → Option Bool //
        (∀ u v, c u v = c v u) ∧ (∀ u v, c u v ≠ none ↔ G.Adj u v) ∧
        (¬ ∃ w : Fin (r+2) → Fin n, ∀ a d, a ≠ d → c (w a) (w d) = some false) ∧
        (¬ ∃ w : Fin (r+1) → Fin n, ∀ a d, a ≠ d → c (w a) (w d) = some true)}
    let B := fun n : ℕ => ⨆ G : SimpleGraph (Fin n), A n G
    let model := fun (n : ℕ) (G : SimpleGraph (Fin n)) (l : ℕ) (m : Fin r → ℕ) =>
      let part : Fin l ⊕ ((i : Fin r) × Fin (m i)) → Option (Fin r) :=
        Sum.elim (fun _ => none) (fun u => some u.1)
      ∃ e : (Fin l ⊕ ((i : Fin r) × Fin (m i))) ≃ Fin n,
        ∀ u v, G.Adj (e u) (e v) ↔ part u ≠ part v
    let W := fun (l : ℕ) (m : Fin r → ℕ) =>
      let E := (∑ u : {u : Fin r × Fin r // u.1 < u.2}, m u.val.1 * m u.val.2) + l * ∑ i, m i
      (2 : ℝ) ^ E * (∑ i, (2 : ℝ)^(-(m i : ℤ)))^l
    (∀ C : ℝ, 1 < C → ∀ᶠ q : ℕ in atTop, ∀ G : SimpleGraph (Fin (r*q+j)),
      A (r*q+j) G = B (r*q+j) →
      ∃ (l : ℕ) (m : Fin r → ℕ), model (r*q+j) G l m ∧ (A (r*q+j) G : ℝ) ≤ C * W l m) →
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ r ∧ (∀ l, l ≤ r → l ≠ p → F l < F p) ∧
      Tendsto (fun q : ℕ => (B (r*q+j) : ℝ) / 2 ^ T q) atTop (𝓝 (F p)) ∧
      ∀ᶠ q : ℕ in atTop,
        (∀ G : SimpleGraph (Fin (r*q+j)), A (r*q+j) G = B (r*q+j) ↔
          ∃ m : Fin r → ℕ, model (r*q+j) G p m ∧ (∀ i t, m i ≤ m t + 1) ∧ ∀ i, p < m i) ∧
        ∀ G H : SimpleGraph (Fin (r*q+j)), A (r*q+j) G = B (r*q+j) →
          A (r*q+j) H = B (r*q+j) → Nonempty (G ≃g H) := by
  intro r F T A B model W hst
  have hr : 2 ≤ r := by unfold r; omega
  have he : F = f r j := formula_eq r j
  rw [he]
  obtain ⟨p, hp⟩ := peak_exists hr hj
  exact ⟨p, hp.1, hp.2.1, hp.2.2, graph_limit hr hj hp hst, graph_unique hr hj hp hst⟩

end RothschildBalance
