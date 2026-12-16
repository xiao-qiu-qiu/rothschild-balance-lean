import RBAsymptotics
import RBGraphLower
import RBGraphIso

open Filter Topology Finset
namespace RB

variable {r j p : ℕ}

/-- The external stability input. The model may depend on the extremizer and
the accuracy. No bounds on its spread or its small part are needed. -/
def Stability (r j : ℕ) : Prop :=
  ∀ C : ℝ, 1 < C → ∀ᶠ q : ℕ in atTop, ∀ G : SimpleGraph (Fin (r*q+j)),
    count r G = best r (r*q+j) →
    ∃ (l : ℕ) (m : Fin r → ℕ), IsModel G l m ∧ (count r G : ℝ) ≤ C * weight l m

/-- An unconditional lower bound for the actual maximum over simple graphs. -/
theorem best_lower (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p) (a : ℝ) (ha : a < f r j p) :
    ∀ᶠ q : ℕ in atTop, a < (best r (r*q+j) : ℝ) / 2 ^ turan r j q := by
  obtain ⟨b, hs, hb⟩ := balanced_exists hr hj hp.2.1
  filter_upwards [eventually_ge_atTop 1, (optimal_limit hr hj hp hs hb).eventually
    (lt_mem_nhds ha)] with q hq hu
  have hle := graph_lower p (parts q b) (lift_balanced hr hj hp.2.1 hs hb hq).1
  exact lt_of_lt_of_le hu (div_le_div_of_nonneg_right hle (by positivity))

private theorem stable_comparison {q l : ℕ} {G : SimpleGraph (Fin (r*q+j))}
    {m : Fin r → ℕ} {C : ℝ} (he : count r G = best r (r*q+j)) (hm : IsModel G l m)
    (h : (count r G : ℝ) ≤ C * weight l m) :
    (best r (r*q+j) : ℝ) / 2 ^ turan r j q ≤ C * score j l (offsets q m) := by
  rw [← he, ← weight_scale (model_size hm), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem graph_limit (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p) (hst : Stability r j) :
    Tendsto (fun q : ℕ => (best r (r*q+j) : ℝ) / 2 ^ turan r j q) atTop (𝓝 (f r j p)) := by
  refine tendsto_order.mpr ⟨best_lower hr hj hp, fun a ha => ?_⟩
  obtain ⟨y, hy, hya⟩ := exists_between ha
  have hf := f_pos hr hj p
  have hc : 1 < y / f r j p := (one_lt_div hf).mpr hy
  filter_upwards [hst _ hc] with q hq
  obtain ⟨G, he⟩ := best_attained r (r*q+j)
  obtain ⟨l, m, hm, h⟩ := hq G he
  refine lt_of_le_of_lt (stable_comparison he hm h) ?_
  have hl := (score_optimum hr hj hp (offsets_sum_iff.mpr (model_size hm))).1
  exact (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ y / f r j p)).trans_lt
    (by rwa [div_mul_cancel₀ _ hf.ne'])

private theorem forced_model (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p)
    (hst : Stability r j) :
    ∀ᶠ q : ℕ in atTop, ∀ G : SimpleGraph (Fin (r*q+j)), count r G = best r (r*q+j) →
      ∃ m : Fin r → ℕ, IsModel G p m ∧ (∀ i t, m i ≤ m t + 1) ∧ ∀ i, p < m i := by
  obtain ⟨a, ha, haf, hgap⟩ := score_gap hr hj hp
  obtain ⟨x, hx, hxf⟩ := exists_between haf
  have hx' := ha.trans_lt hx
  have hc : 1 < f r j p / x := (one_lt_div hx').mpr hxf
  have hc0 : 0 < f r j p / x := by linarith
  have hlt : f r j p / x * a < f r j p :=
    (mul_lt_mul_of_pos_left hx hc0).trans_eq (div_mul_cancel₀ _ hx'.ne')
  filter_upwards [hst _ hc, best_lower hr hj hp _ hlt, eventually_ge_atTop (p+2)] with q hq hlow hbig
  intro G he
  obtain ⟨l, m, hm, h⟩ := hq G he
  have hs := offsets_sum_iff.mpr (model_size hm)
  rcases hgap l (offsets q m) hs with ⟨rfl, hb⟩ | hle
  · refine ⟨m, hm, offsets_balanced_iff.mp hb, fun i => ?_⟩
    have := balanced_bounds hr hj hp.2.1 hs hb i
    unfold offsets at this
    omega
  · exact (hlow.not_ge ((stable_comparison he hm h).trans
      (mul_le_mul_of_nonneg_left hle hc0.le))).elim

private theorem count_mono_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    count r H ≤ count r G := by
  let pull : {c // valid r H c} → {c // valid r G c} := fun c =>
    ⟨fun u v => c.val (e u) (e v), fun u v => c.property.1 _ _,
      fun u v => (c.property.2.1 _ _).trans e.map_adj_iff,
      fun ⟨w, hw⟩ => c.property.2.2.1 ⟨e ∘ w, hw⟩,
      fun ⟨w, hw⟩ => c.property.2.2.2 ⟨e ∘ w, hw⟩⟩
  apply Nat.card_le_card_of_injective pull
  intro c d h
  apply Subtype.ext
  funext u v
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective u
  obtain ⟨b, rfl⟩ := e.toEquiv.surjective v
  exact congrFun (congrFun (congrArg Subtype.val h) a) b

theorem graph_unique (hr : 2 ≤ r) (hj : j < r) (hp : Peak r j p) (hst : Stability r j) :
    ∀ᶠ q : ℕ in atTop,
      (∀ G : SimpleGraph (Fin (r*q+j)), count r G = best r (r*q+j) ↔
        ∃ m : Fin r → ℕ, IsModel G p m ∧ (∀ i t, m i ≤ m t + 1) ∧ ∀ i, p < m i) ∧
      ∀ G H : SimpleGraph (Fin (r*q+j)), count r G = best r (r*q+j) →
        count r H = best r (r*q+j) → Nonempty (G ≃g H) := by
  filter_upwards [forced_model hr hj hp hst] with q hq
  have iso (G H : SimpleGraph (Fin (r*q+j))) (he : count r H = best r (r*q+j))
      (hg : ∃ m : Fin r → ℕ, IsModel G p m ∧ (∀ i t, m i ≤ m t + 1) ∧ ∀ i, p < m i) :
      Nonempty (G ≃g H) := by
    obtain ⟨m, hm, hbm, _⟩ := hg
    obtain ⟨d, hd, hbd, _⟩ := hq H he
    exact model_iso hm hd (sizes_perm hr hj hp.2.1 (model_size hm) (model_size hd) hbm hbd)
  refine ⟨fun G => ⟨hq G, fun hg => ?_⟩, fun G H hg hh => iso G H hh (hq G hg)⟩
  obtain ⟨H, he⟩ := best_attained r (r*q+j)
  obtain ⟨e⟩ := iso G H he hg
  exact le_antisymm (count_le_best G) (he.symm.trans_le (count_mono_iso e))

end RB
