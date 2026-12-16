import RBInteger
import RBAsymptotics

open RB Finset Filter Topology
namespace RothschildBalance

/-- Witness that the denominator exponent is the edge count of a balanced
complete `r`-partite graph, for every quotient and residue. -/
theorem turan_count {r j : ℕ} (hj : j < r) (q : ℕ) :
    let T := (((r : ℤ) * q + j) ^ 2 - ((r : ℤ) * q ^ 2 + 2 * q * j + j)) / 2
    ∃ m : Fin r → ℕ, (∑ i, m i) = r*q+j ∧ (∀ i, m i = q ∨ m i = q+1) ∧
      ((∑ p : {p : Fin r × Fin r // p.1 < p.2}, m p.val.1 * m p.val.2 : ℕ) : ℤ) = T ∧
      2 * T = ((r : ℤ)*q+j)^2 - ((r : ℤ)*q^2 + 2*q*j+j) := by
  obtain ⟨s, _, hcard⟩ := exists_subset_card_eq
    (show j ≤ (univ : Finset (Fin r)).card by simpa using hj.le)
  let m := fun i => q + if i ∈ s then 1 else 0
  have hs : (∑ i, m i) = r*q+j := by
    simp [m, sum_add_distrib, hcard]
  have hsq : (∑ i, (m i : ℤ)^2) = (r : ℤ)*q^2 + 2*q*j+j := by
    calc
      _ = ∑ i, ((q : ℤ)^2 + if i ∈ s then 2*(q : ℤ) + 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ s <;> simp [m, hi]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_ite_mem univ s (fun _ => 2*(q : ℤ) + 1), univ_inter, sum_const, hcard,
          nsmul_eq_mul]
        ring
  have he := twice_edges 0 m
  have ht : (∑ i, (m i : ℤ)) = (r : ℤ)*q+j := by exact_mod_cast hs
  rw [ht, hsq] at he
  simp only [edges, zero_mul, add_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  refine ⟨m, hs, fun i => ?_, ?_, ?_⟩
  · unfold m
    split <;> simp
  · omega
  · omega

/-- Full first-order formula for the exact star count along any fixed
integer offset pattern, with no balance assumption. -/
theorem fixed_pattern_limit {r j l : ℕ} (b : Fin r → ℤ)
    (hs : (∑ i, b i) + (l : ℤ) = j) :
    let m := fun (q : ℕ) (i : Fin r) => ((q : ℤ) + b i).toNat
    let E := fun q => (∑ p : {p : Fin r × Fin r // p.1 < p.2}, m q p.val.1 * m q p.val.2)
      + l * ∑ i, m q i
    let T := fun q : ℕ => (((r : ℤ)*q+j)^2 - ((r : ℤ)*q^2 + 2*q*j+j)) / 2
    Tendsto (fun q => (2 : ℝ) ^ E q * (1 - ∏ i, (1 - (2 : ℝ) ^ (-(m q i : ℤ))))^l /
      2 ^ T q) atTop (𝓝 ((2 : ℝ) ^ (((j : ℤ) - (l : ℤ)^2 - ∑ i, b i ^ 2) / 2) *
        (∑ i, (2 : ℝ) ^ (-b i)) ^ l)) :=
  stars_limit hs

/-- The exact product-count optimization and its multiplier, over every
partition of `r*q+j` with a distinguished part of arbitrary size. -/
theorem residue_asymptotics {k j : ℕ} (hk : 3 ≤ k) (hj : j < k-1) :
    let r := k-1
    let F := fun l : ℕ => if l ≤ j then
      (2 : ℝ) ^ (-(Nat.choose l 2 : ℤ)) * ((r : ℝ) - (j - (l : ℝ))/2)^l
      else (2 : ℝ) ^ ((j : ℤ) - (Nat.choose (l+1) 2 : ℤ)) * ((r : ℝ) + l - j)^l
    let T := fun q : ℕ => (((r : ℤ)*q+j)^2 - ((r : ℤ)*q^2 + 2*q*j+j)) / 2
    let E := fun (l : ℕ) (m : Fin r → ℕ) =>
      (∑ u : {u : Fin r × Fin r // u.1 < u.2}, m u.val.1 * m u.val.2) + l * ∑ i, m i
    let W := fun (l : ℕ) (m : Fin r → ℕ) =>
      (2 : ℝ)^E l m * (∑ i, (2 : ℝ)^(-(m i : ℤ)))^l
    let S := fun (l : ℕ) (m : Fin r → ℕ) =>
      (2 : ℝ)^E l m * (1 - ∏ i, (1 - (2 : ℝ)^(-(m i : ℤ))))^l
    ∃ p : ℕ, 2 ≤ p ∧ p ≤ r ∧ (∀ l, l ≤ r → l ≠ p → F l < F p) ∧
      (∀ (q l : ℕ) (m : Fin r → ℕ), (∑ i, m i) + l = r*q+j →
        W l m / 2^T q ≤ F p ∧ (W l m / 2^T q = F p ↔ l = p ∧ ∀ i t, m i ≤ m t + 1)) ∧
      (∃ M : ℕ → Fin r → ℕ,
        (∀ q, 1 ≤ q → (∑ i, M q i) + p = r*q+j ∧ (∀ i t, M q i ≤ M q t + 1) ∧
          W p (M q) / 2^T q = F p) ∧
        Tendsto (fun q => S p (M q) / 2^T q) atTop (𝓝 (F p)) ∧
        ∀ᶠ q : ℕ in atTop, (∀ i, p < M q i) ∧
          ∀ (l : ℕ) (m : Fin r → ℕ), (∑ i, m i) + l = r*q+j →
            S l m ≤ S p (M q) ∧
            (S l m = S p (M q) ↔ l = p ∧ ∀ i t, m i ≤ m t + 1) ∧
            (S l m = S p (M q) → ∃ σ : Equiv.Perm (Fin r), ∀ i, m i = M q (σ i))) ∧
      Tendsto (fun q : ℕ => sSup {x : ℝ | ∃ (l : ℕ) (m : Fin r → ℕ),
        (∑ i, m i) + l = r*q+j ∧ x = S l m} / 2^T q) atTop (𝓝 (F p)) := by
  intro r F T E W S
  have hr : 2 ≤ r := by unfold r; omega
  have he : F = f r j := formula_eq r j
  rw [he]
  obtain ⟨p, hp⟩ := peak_exists hr hj
  obtain ⟨b, hs, hb⟩ := balanced_exists hr hj hp.2.1
  have hlim := optimal_limit hr hj hp hs hb
  have hopt := stars_optimum hr hj hp hs hb
  have hlift := fun {q : ℕ} (hq : 1 ≤ q) => lift_balanced hr hj hp.2.1 hs hb hq
  refine ⟨p, hp.1, hp.2.1, hp.2.2, fun _ _ _ ht => weight_optimum hr hj hp ht,
    ⟨fun q => parts q b, ?_, hlim, ?_⟩, hlim.congr' ?_⟩
  · intro q hq
    obtain ⟨ht, _, _, hm⟩ := hlift hq
    exact ⟨ht, hm, (weight_optimum hr hj hp ht).2.mpr ⟨rfl, hm⟩⟩
  · filter_upwards [eventually_ge_atTop (p+2), hopt] with q hq hmax
    obtain ⟨ht, _, hbig, hm⟩ := hlift (show 1 ≤ q by omega)
    refine ⟨fun i => by have := hbig i; change p < parts q b i; omega,
      fun l m hu => ⟨(hmax l m hu).1, (hmax l m hu).2, fun heq => ?_⟩⟩
    obtain ⟨rfl, hbal⟩ := (hmax l m hu).2.mp heq
    exact sizes_perm hr hj hp.2.1 ht hu hm hbal
  · filter_upwards [eventually_ge_atTop 1, hopt] with q hq hmax
    have hg : IsGreatest {x : ℝ | ∃ (l : ℕ) (m : Fin r → ℕ),
        (∑ i, m i) + l = r*q+j ∧ x = S l m} (stars p (parts q b)) := by
      refine ⟨⟨p, parts q b, (hlift hq).1, rfl⟩, ?_⟩
      rintro x ⟨l, m, ht, rfl⟩
      exact (hmax l m ht).1
    rw [hg.csSup_eq]
    rfl

end RothschildBalance
