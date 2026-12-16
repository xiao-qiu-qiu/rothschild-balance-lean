import RBColour
import RBGraphDefs
import RBEdges

/-! Embed the counted star colourings into the valid colourings of a single
complete multipartite graph on `Fin n`. -/

namespace RB

namespace GraphLower

variable {r n l : ℕ} {m : Fin r → ℕ}

private abbrev Large (m : Fin r → ℕ) := (i : Fin r) × Fin (m i)

private abbrev Vertex (l : ℕ) (m : Fin r → ℕ) := Fin l ⊕ Large m

private abbrev FreeEdge (m : Fin r → ℕ) :=
  (p : {p : Fin r × Fin r // p.1 < p.2}) × Fin (m p.val.1) × Fin (m p.val.2)

private abbrev Code (l : ℕ) (m : Fin r → ℕ) :=
  {c : (FreeEdge m → Bool) × (Fin l → (i : Fin r) → Fin (m i) → Bool) //
    ∀ x, ∃ i, ∀ y, c.2 x i y = false}

private def part : Vertex l m → Option (Fin r) :=
  Sum.elim (fun _ => none) (fun u => some u.1)

private def host (e : Fin n ≃ Vertex l m) : SimpleGraph (Fin n) :=
  SimpleGraph.comap (part ∘ e) ⊤

-- These two functions unfold to the edge lookup in `multipartite_star_valid`.
private def between (c : Code l m) (u v : Large m) : Option Bool :=
  if h : u.1 < v.1 then some (c.val.1 ⟨⟨(u.1, v.1), h⟩, u.2, v.2⟩)
  else if h : v.1 < u.1 then some (c.val.1 ⟨⟨(v.1, u.1), h⟩, v.2, u.2⟩)
  else none

private def paint (c : Code l m) : Vertex l m → Vertex l m → Option Bool :=
  Sum.elim
    (fun x => Sum.elim (fun _ => none) (fun v => some (c.val.2 x v.1 v.2)))
    (fun u => Sum.elim (fun x => some (c.val.2 x u.1 u.2)) (between c u))

private theorem paint_spec (c : Code l m) (u v : Vertex l m) :
    paint c u v = paint c v u ∧ (paint c u v ≠ none ↔ part u ≠ part v) := by
  rcases u with x | ⟨i, y⟩ <;> rcases v with z | ⟨j, w⟩
  · simp [paint, part]
  · simp [paint, part]
  · simp [paint, part]
  · rcases lt_trichotomy i j with h | rfl | h
    · simp [paint, part, between, h, h.not_gt, h.ne]
    · simp [paint, part, between]
    · simp [paint, part, between, h, h.not_gt, h.ne']

-- Read back each increasing pair of large parts and each small-to-large star.
private theorem paint_injective : Function.Injective (paint (l := l) (m := m)) := by
  intro c d h
  apply Subtype.ext
  apply Prod.ext
  · funext p
    rcases p with ⟨⟨⟨i, j⟩, hij⟩, y, z⟩
    have he := congrFun (congrFun h (.inr ⟨i, y⟩)) (.inr ⟨j, z⟩)
    simpa [paint, between, hij] using he
  · funext x i y
    exact Option.some.inj (congrFun (congrFun h (.inl x)) (.inr ⟨i, y⟩))

private theorem paint_valid (e : Fin n ≃ Vertex l m) (c : Code l m) :
    valid r (host e) (fun a b => paint c (e a) (e b)) := by
  have h := multipartite_star_valid m l c.val c.property
  refine ⟨fun a b => (paint_spec c (e a) (e b)).1,
    fun a b => (paint_spec c (e a) (e b)).2, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    exact h.1 ⟨e ∘ w, hw⟩
  · rintro ⟨w, hw⟩
    exact h.2 ⟨e ∘ w, hw⟩

private theorem code_card_le_count (e : Fin n ≃ Vertex l m) :
    Fintype.card (Code l m) ≤ count r (host e) := by
  let encode : Code l m → {f // valid r (host e) f} :=
    fun c => ⟨fun a b => paint c (e a) (e b), paint_valid e c⟩
  have hinj : Function.Injective encode := by
    intro c d h
    apply paint_injective
    funext u v
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨b, rfl⟩ := e.surjective v
    exact congrFun (congrFun (congrArg Subtype.val h) a) b
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective encode hinj

end GraphLower

open GraphLower in
/-- The star family on any prescribed part sizes bounds the extremal count from below. -/
theorem graph_lower {r n : ℕ} (l : ℕ) (m : Fin r → ℕ) (hs : (∑ i, m i) + l = n) :
    (2 : ℝ) ^ (edges l m) * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m i : ℤ)))) ^ l ≤
      (best r n : ℝ) := by
  have hcard : Fintype.card (Vertex l m) = n := by
    simp only [Vertex, Large, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    exact (Nat.add_comm _ _).trans hs
  let e : Fin n ≃ Vertex l m := (Fintype.equivFinOfCardEq hcard).symm
  calc
    _ = (Fintype.card (Code l m) : ℝ) := (multipartite_star_count m l).symm
    _ ≤ (best r n : ℝ) :=
      Nat.cast_le.mpr ((code_card_le_count e).trans (count_le_best (host e)))

end RB
