import Erdos544.RamseySubquadratic

/-!
# Erdős 544, part ii: blockers of maximum independent sets in critical graphs

Everything is about a triangle-free `G` of order `R(3,a+1) - 1` with independence number `a`.
**The upper frontier is not discharged here.** Mixed resilience is a reformulation of resilience,
not an improvement of it.
-/

namespace Erdos544.Blocker

open Finset SimpleGraph Filter
open Erdos544.Ext Erdos544.Cover Erdos544.Frontier Erdos544.Subq

/-! ## Resilience -/

/-- Every set of fewer than `g` vertices is avoided by an independent `a`-set. -/
def Resilient {V : Type*} (G : SimpleGraph V) (a g : ℕ) : Prop :=
  ∀ T : Finset V, T.card < g → ∃ I, Indep G I ∧ I.card = a ∧ Disjoint I T

section general
variable {V : Type*} {G : SimpleGraph V}

/-- **Gap = resilience.** A blocker of size below the gap cannot exist in a critical graph. -/
theorem resilient_of_critical [Fintype V] (hG : TF G) {b g : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2))
    (hg : classicalRamsey 3 (b + 1) + g ≤ classicalRamsey 3 (b + 2)) : Resilient G (b + 1) g := by
  intro T hT
  by_contra hno
  have := delete_ramsey (b := b) hG T (fun I hI hd => by
    by_contra hlt
    obtain ⟨I', h1, h2⟩ := exists_subset_card_eq (show b + 1 ≤ I.card by omega)
    exact hno ⟨I', indep_subset hI h1, h2, hd.mono_left h1⟩)
  omega

/-- **A blocker bounds the gap.** -/
theorem gap_le_blocker [Fintype V] (hG : TF G) {b : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2)) (T : Finset V)
    (hT : ∀ I, Indep G I → I.card = b + 1 → ¬ Disjoint I T) :
    classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + T.card := by
  by_contra hlt
  obtain ⟨I, h1, h2, h3⟩ := resilient_of_critical (g := T.card + 1) hG hn (by omega) T (by omega)
  exact hT I h1 h2 h3

/-! ## Critical expansion -/

open Classical in
/-- Open neighbourhood of a set. -/
noncomputable def nbrs [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun u => ∃ s ∈ S, G.Adj s u

/-- **Expansion of independent sets**, `R(3,a+1) ≤ R(3,b+1) + |S| + |N(S)|` for `|S| + b = a`. -/
theorem critical_expansion [Fintype V] (hG : TF G) {a b : ℕ} (hC : Cap G a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) {S : Finset V} (hS : Indep G S)
    (hb : S.card + b = a) :
    classicalRamsey 3 (a + 1) ≤ classicalRamsey 3 (b + 1) + S.card + (nbrs G S).card := by
  classical
  have h := delete_ramsey (b := b) hG (S ∪ nbrs G S) (fun I hI hd => by
    rw [disjoint_union_right] at hd
    have hno : ∀ s ∈ S, ∀ u ∈ I, ¬ G.Adj s u := fun s hs u hu h =>
      Finset.disjoint_left.1 hd.2 hu (mem_filter.2 ⟨mem_univ _, s, hs, h⟩)
    have := hC (I ∪ S) (by
      intro x hx y hy h
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hI x hx y hy h
      · exact hno y hy x hx h.symm
      · exact hno x hx y hy h
      · exact hS x hx y hy h)
    rw [card_union_of_disjoint hd.1] at this
    omega)
  have := card_union_le S (nbrs G S)
  omega

open Classical in
/-- **Active degree.** Only neighbours lying in maximum independent sets count:
the gap is at most one more than their number, for every vertex `v`. -/
theorem gap_le_active_degree [Fintype V] (hG : TF G) {b : ℕ} (hC : Cap G (b + 1))
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2)) (v : V) :
    classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + 1 +
      (univ.filter fun u => G.Adj v u ∧ ∃ I, Indep G I ∧ I.card = b + 1 ∧ u ∈ I).card := by
  set X := univ.filter fun u => G.Adj v u ∧ ∃ I, Indep G I ∧ I.card = b + 1 ∧ u ∈ I with hX
  have h := gap_le_blocker hG hn (insert v X) (by
    intro I hI hc hd
    rw [disjoint_insert_right] at hd
    have hno : ∀ u ∈ I, ¬ G.Adj v u := fun u hu h =>
      Finset.disjoint_left.1 hd.2 hu (mem_filter.2 ⟨mem_univ _, h, I, hI, hc, hu⟩)
    have := hC (insert v I) (by
      intro x hx y hy h
      rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
      · exact h.ne (hx.trans hy.symm)
      · exact hno y hy (hx ▸ h)
      · exact hno x hx (hy ▸ h.symm)
      · exact hI x hx y hy h)
    rw [card_insert_of_notMem hd.1] at this
    omega)
  have := card_insert_le v X
  omega

/-! ## Greedy blockers and the number of maximum independent sets -/

/-- Greedy hitting: `t` vertices leave at most a `(1 - a/n)^t` fraction of a family of `a`-sets. -/
theorem greedy [Fintype V] [DecidableEq V] (𝓕 : Finset (Finset V)) {a : ℕ}
    (h𝓕 : ∀ I ∈ 𝓕, a ≤ I.card) (t : ℕ) : ∃ T : Finset V, T.card ≤ t ∧
      (𝓕.filter fun I => Disjoint I T).card * Fintype.card V ^ t ≤
        𝓕.card * (Fintype.card V - a) ^ t := by
  induction t with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨T, h1, h2⟩ := ih
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨T, by omega, by simp [Fintype.card_eq_zero]⟩
    set 𝓔 := 𝓕.filter fun I => Disjoint I T with h𝓔
    have hsum : 𝓔.card * a ≤ ∑ v : V, (𝓔.filter fun I => v ∈ I).card := by
      have : ∑ v : V, (𝓔.filter fun I => v ∈ I).card = ∑ I ∈ 𝓔, I.card := by
        simp only [card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun I _ => by simp
      rw [this, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun I hI => h𝓕 I (mem_filter.1 hI).1
    obtain ⟨v, hv⟩ : ∃ v : V, 𝓔.card * a ≤ Fintype.card V * (𝓔.filter fun I => v ∈ I).card := by
      by_contra hno
      push Not at hno
      have h3 : ∑ v : V, Fintype.card V * (𝓔.filter fun I => v ∈ I).card <
          ∑ _v : V, 𝓔.card * a := sum_lt_sum_of_nonempty univ_nonempty fun v _ => hno v
      rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at h3
      exact absurd (Nat.mul_le_mul_left _ hsum) (not_le.2 h3)
    refine ⟨insert v T, (card_insert_le _ _).trans (by omega), ?_⟩
    have hnew : (𝓕.filter fun I => Disjoint I (insert v T)) = 𝓔.filter fun I => v ∉ I := by
      ext I
      simp only [h𝓔, mem_filter, disjoint_insert_right]
      tauto
    have hsplit := card_filter_add_card_filter_not (s := 𝓔) (fun I => v ∈ I)
    have hstep : (𝓔.filter fun I => v ∉ I).card * Fintype.card V ≤
        𝓔.card * (Fintype.card V - a) := by
      rw [Nat.mul_sub]
      have : 𝓔.card * Fintype.card V = Fintype.card V * (𝓔.filter fun I => v ∈ I).card +
          (𝓔.filter fun I => v ∉ I).card * Fintype.card V := by rw [← hsplit]; ring
      omega
    rw [hnew, pow_succ, pow_succ]
    calc _ = ((𝓔.filter fun I => v ∉ I).card * Fintype.card V) * Fintype.card V ^ t := by ring
      _ ≤ (𝓔.card * (Fintype.card V - a)) * Fintype.card V ^ t := Nat.mul_le_mul_right _ hstep
      _ = (𝓔.card * Fintype.card V ^ t) * (Fintype.card V - a) := by ring
      _ ≤ (𝓕.card * (Fintype.card V - a) ^ t) * (Fintype.card V - a) := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

open Classical in
/-- Independent sets of size `a`. -/
noncomputable def maxSets [Fintype V] (G : SimpleGraph V) (a : ℕ) : Finset (Finset V) :=
  univ.filter fun I => Indep G I ∧ I.card = a

/-- **Few maximum independent sets give a small gap.** -/
theorem gap_le_of_few [Fintype V] (hG : TF G) {b t : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2))
    (h : (maxSets G (b + 1)).card * (Fintype.card V - (b + 1)) ^ t < Fintype.card V ^ t) :
    classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + t := by
  classical
  obtain ⟨T, h1, h2⟩ := greedy (maxSets G (b + 1)) (a := b + 1)
    (fun I hI => (mem_filter.1 hI).2.2.ge) t
  have h3 := gap_le_blocker hG hn T (fun I hI hc hd => by
    have : 1 ≤ ((maxSets G (b + 1)).filter fun I => Disjoint I T).card :=
      card_pos.2 ⟨I, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hI, hc⟩, hd⟩⟩
    have := Nat.mul_le_mul_right (Fintype.card V ^ t) this
    omega)
  omega

theorem bernoulli (m a t : ℕ) : m ^ t * (m + t * a) ≤ (m + a) ^ t * m := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc m ^ (t + 1) * (m + (t + 1) * a) ≤ (m ^ t * (m + t * a)) * (m + a) := by
          rw [pow_succ]; nlinarith [Nat.zero_le (m ^ t * (t * a * a))]
      _ ≤ ((m + a) ^ t * m) * (m + a) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

end general

/-- **A linear gap forces many maximum independent sets.** For all `ε > 0` and `Q`, for all large
`k` with `R(3,k+1) - R(3,k) > ε k`, every critical graph has more than `Q` independent `k`-sets. -/
theorem eventually_many_max {ε : ℝ} (hε : 0 < ε) (Q : ℕ) : ∀ᶠ k : ℕ in atTop, ε * k < gapR k →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), TF G → Cap G k → n + 1 = classicalRamsey 3 (k + 1) →
      Q < (maxSets G k).card := by
  have h1 := (tendsto_add_atTop_nat 1).eventually
    (ramsey_le_eps (show 0 < ε / (8 * (Q + 1)) by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  filter_upwards [h1, eventually_ge_atTop (K + 1)] with k hR hk hgap n G hG hC hn
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  by_contra hQ
  push Not at hQ
  set x : ℝ := ((b + 1 : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le b)
  have hεx : 2 < ε * x := by
    have h2 : 2 / ε < x := hK.trans (by rw [hx]; exact_mod_cast hk)
    rw [div_lt_iff₀ hε] at h2
    linarith
  let t := ⌊ε * x⌋₊
  have ht1 : (t : ℝ) ≤ ε * x := Nat.floor_le (by positivity)
  have ht2 : ε * x < t + 1 := Nat.lt_floor_add_one _
  have hnR : (n : ℝ) ≤ ε / (8 * (Q + 1)) * (x + 1) ^ 2 := by
    have h2 : (n : ℝ) + 1 = classicalRamsey 3 (b + 1 + 1) := by exact_mod_cast hn
    have h3 : ((b + 1 + 1 : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
    rw [h3] at hR
    linarith
  have hQn : (Q : ℝ) * n ≤ t * x := by
    have h2 : (Q : ℝ) * n ≤ (Q + 1) * (ε / (8 * (Q + 1)) * (x + 1) ^ 2) :=
      mul_le_mul (by linarith) hnR (Nat.cast_nonneg _) (by positivity)
    have h3 : ((Q : ℝ) + 1) * (ε / (8 * (Q + 1)) * (x + 1) ^ 2) = ε / 8 * (x + 1) ^ 2 := by
      field_simp
    have h4 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h5 : ε / 8 * (x + 1) ^ 2 ≤ ε / 8 * (4 * x ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : ε * x / 2 * x ≤ t * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have hQn' : Q * n ≤ t * (b + 1) := by rw [hx] at hQn; exact_mod_cast hQn
  have hnb : b + 1 ≤ n := by
    have h1 := ramsey_ge (b + 1) (by omega)
    omega
  have hfew : (maxSets G (b + 1)).card * (Fintype.card (Fin n) - (b + 1)) ^ t <
      Fintype.card (Fin n) ^ t := by
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hQ).trans_lt ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + (b + 1) := ⟨n - (b + 1), by omega⟩
    rw [Nat.add_sub_cancel]
    have htpos : t ≠ 0 := by
      intro h0
      rw [h0] at ht2
      norm_num at ht2
      linarith
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_pow htpos, mul_zero]
      positivity
    · have h2 := bernoulli m (b + 1) t
      have h3 : 0 < m ^ t := by positivity
      by_contra hle
      push Not at hle
      have h4 := Nat.mul_le_mul_right m hle
      have h5 : m ^ t * (Q * m) < m ^ t * (m + t * (b + 1)) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith) h3
      nlinarith
  have h2 := gap_le_of_few hG (by simpa using hn) hfew
  have h3 : (classicalRamsey 3 (b + 1 + 1) : ℝ) ≤ classicalRamsey 3 (b + 1) + t := by exact_mod_cast h2
  unfold gapR at hgap
  linarith

/-! ## Tight exchanges relative to a maximum independent set -/

section tight
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C X Y : Finset V}
  {a : ℕ}

/-- `N_A(B)`. -/
def NA (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Finset V :=
  A.filter fun x => ∃ b ∈ B, G.Adj x b

omit [DecidableEq V] in
theorem mem_NA {x : V} : x ∈ NA G A B ↔ x ∈ A ∧ ∃ b ∈ B, G.Adj x b := mem_filter

theorem NA_mono (h : B ⊆ C) : NA G A B ⊆ NA G A C := fun _ hx =>
  have ⟨h1, b, hb, h2⟩ := mem_NA.1 hx
  mem_NA.2 ⟨h1, b, h hb, h2⟩

theorem NA_union : NA G A (B ∪ C) = NA G A B ∪ NA G A C := by
  ext x
  simp only [mem_NA, mem_union, or_and_right, exists_or, and_or_left]

/-- `B` is independent, outside `A`, and exchanges with exactly `|B|` vertices of `A`. -/
def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  Indep G B ∧ Disjoint A B ∧ (NA G A B).card = B.card

theorem swap_indep (hA : Indep G A) (hB : Indep G B) : Indep G (A \ NA G A B ∪ B) := by
  intro x hx y hy h
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact hA x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1 h
  · exact (Finset.mem_sdiff.1 hx).2 (mem_NA.2 ⟨(Finset.mem_sdiff.1 hx).1, y, hy, h⟩)
  · exact (Finset.mem_sdiff.1 hy).2 (mem_NA.2 ⟨(Finset.mem_sdiff.1 hy).1, x, hx, h.symm⟩)
  · exact hB x hx y hy h

theorem swap_card (hd : Disjoint A B) :
    (A \ NA G A B ∪ B).card + (NA G A B).card = A.card + B.card := by
  rw [card_union_of_disjoint (hd.mono_left sdiff_subset)]
  have : (A \ NA G A B).card + (NA G A B).card = A.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

/-- Hall-type expansion into a maximum independent set. -/
theorem hall (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a) (hB : Indep G B)
    (hd : Disjoint A B) : B.card ≤ (NA G A B).card := by
  have h1 := hC _ (swap_indep hA hB)
  have h2 := swap_card (G := G) hd
  omega

/-- Every maximum independent set is a tight swap of `A`. -/
theorem tight_of_max (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a) {I : Finset V}
    (hI : Indep G I) (hIa : I.card = a) :
    Tight G A (I \ A) ∧ I = A \ NA G A (I \ A) ∪ (I \ A) := by
  have hB : Indep G (I \ A) := indep_subset hI sdiff_subset
  have hd : Disjoint A (I \ A) := disjoint_sdiff
  have hsub : I ⊆ A \ NA G A (I \ A) ∪ (I \ A) := by
    intro x hx
    by_cases hxA : x ∈ A
    · refine mem_union_left _ (Finset.mem_sdiff.2 ⟨hxA, fun h => ?_⟩)
      obtain ⟨-, b, hb, h⟩ := mem_NA.1 h
      exact hI x hx b (Finset.mem_sdiff.1 hb).1 h
    · exact mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxA⟩)
  have h1 := hC _ (swap_indep hA hB)
  have h2 := swap_card (G := G) hd
  have h3 := card_le_card hsub
  exact ⟨⟨hB, hd, by omega⟩, eq_of_subset_of_card_le hsub (by omega)⟩

/-- **Mixed-coordinate form of resilience**, an exact reformulation. -/
theorem resilient_iff_mixed (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a) (g : ℕ) :
    Resilient G a g ↔ ∀ X Y : Finset V, X ⊆ A → Disjoint A Y → X.card + Y.card < g →
      ∃ B, Tight G A B ∧ Disjoint B Y ∧ X ⊆ NA G A B := by
  constructor
  · intro h X Y hX hY hc
    obtain ⟨I, hI, hIa, hd⟩ := h (X ∪ Y) ((card_union_le _ _).trans_lt hc)
    rw [disjoint_union_right] at hd
    obtain ⟨h1, h2⟩ := tight_of_max hC hA hAa hI hIa
    refine ⟨I \ A, h1, hd.2.mono_left sdiff_subset, fun x hx => ?_⟩
    by_contra hxN
    refine Finset.disjoint_left.1 hd.1 ?_ hx
    rw [h2]
    exact mem_union_left _ (Finset.mem_sdiff.2 ⟨hX hx, hxN⟩)
  · intro h T hT
    obtain ⟨B, h1, h2, h3⟩ := h (T ∩ A) (T \ A) inter_subset_right disjoint_sdiff (by
      rwa [card_inter_add_card_sdiff])
    refine ⟨_, swap_indep hA h1.1, ?_, ?_⟩
    · have := swap_card (G := G) h1.2.1
      have := h1.2.2
      omega
    · rw [Finset.disjoint_left]
      intro x hx hxT
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨hxA, hxN⟩ := Finset.mem_sdiff.1 hx
        exact hxN (h3 (mem_inter.2 ⟨hxT, hxA⟩))
      · exact Finset.disjoint_left.1 h2 hx (Finset.mem_sdiff.2
          ⟨hxT, fun hxA => Finset.disjoint_left.1 h1.2.1 hxA hx⟩)

/-- **Conflict inequality.** If removing `D` makes `B ∪ C` independent, then
`|N_A(B) ∩ N_A(C)| ≤ |B ∩ C| + |D|`. -/
theorem conflict_le (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a) (hB : Tight G A B)
    (hC' : Tight G A C) (D : Finset V) (hD : Indep G ((B ∪ C) \ D)) :
    (NA G A B ∩ NA G A C).card ≤ (B ∩ C).card + D.card := by
  have h1 := hall hC hA hAa hD ((disjoint_union_right.2 ⟨hB.2.1, hC'.2.1⟩).mono_right sdiff_subset)
  have h2 := card_le_card (NA_mono (G := G) (A := A) (sdiff_subset : (B ∪ C) \ D ⊆ B ∪ C))
  rw [NA_union] at h2
  have h3 := le_card_sdiff D (B ∪ C)
  have h4 := card_union_add_card_inter B C
  have h5 := card_union_add_card_inter (NA G A B) (NA G A C)
  have h6 := hB.2.2
  have h7 := hC'.2.2
  omega

/-- **Compatible closure.** If `B ∪ C` is independent, unions and intersections stay tight and
`N_A(B ∩ C) = N_A(B) ∩ N_A(C)`. -/
theorem compatible_closure (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a) (hB : Tight G A B)
    (hC' : Tight G A C) (hBC : Indep G (B ∪ C)) :
    Tight G A (B ∪ C) ∧ Tight G A (B ∩ C) ∧ NA G A (B ∩ C) = NA G A B ∩ NA G A C := by
  have h1 := conflict_le hC hA hAa hB hC' ∅ (by simpa using hBC)
  have hi : Indep G (B ∩ C) := indep_subset hB.1 inter_subset_left
  have hdi : Disjoint A (B ∩ C) := hB.2.1.mono_right inter_subset_left
  have h2 := hall hC hA hAa hi hdi
  have hsub : NA G A (B ∩ C) ⊆ NA G A B ∩ NA G A C :=
    subset_inter (NA_mono inter_subset_left) (NA_mono inter_subset_right)
  have h3 := card_le_card hsub
  rw [card_empty] at h1
  have hdu : Disjoint A (B ∪ C) := disjoint_union_right.2 ⟨hB.2.1, hC'.2.1⟩
  have h4 := card_union_add_card_inter B C
  have h5 := card_union_add_card_inter (NA G A B) (NA G A C)
  have h6 := hB.2.2
  have h7 := hC'.2.2
  refine ⟨⟨hBC, hdu, ?_⟩, ⟨hi, hdi, by omega⟩, eq_of_subset_of_card_le hsub (by omega)⟩
  rw [NA_union]
  omega

/-- **Private neighbours.** In a tight witness `B` of minimum size among those avoiding `Y` with
`X ⊆ N_A(B)`, every exchanged vertex outside `X` has at least two neighbours in `B`. -/
theorem minimal_two_neighbours (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a)
    (hB : Tight G A B) (hY : Disjoint B Y) (hX : X ⊆ NA G A B)
    (hmin : ∀ B', Tight G A B' → Disjoint B' Y → X ⊆ NA G A B' → B.card ≤ B'.card)
    {x : V} (hx : x ∈ NA G A B) (hxX : x ∉ X) : 2 ≤ (B.filter (G.Adj x)).card := by
  obtain ⟨hxA, b, hb, hxb⟩ := mem_NA.1 hx
  by_contra hlt
  have honly : ∀ b' ∈ B, G.Adj x b' → b' = b := fun b' hb' h =>
    card_le_one.1 (by omega) b' (mem_filter.2 ⟨hb', h⟩) b (mem_filter.2 ⟨hb, hxb⟩)
  have hd : Disjoint A (B.erase b) := hB.2.1.mono_right (erase_subset _ _)
  have hi : Indep G (B.erase b) := indep_subset hB.1 (erase_subset _ _)
  have hsub : NA G A (B.erase b) ⊆ (NA G A B).erase x := fun y hy =>
    mem_erase.2 ⟨by
      rintro rfl
      obtain ⟨-, b', hb', h⟩ := mem_NA.1 hy
      exact (mem_erase.1 hb').1 (honly b' (mem_erase.1 hb').2 h), NA_mono (erase_subset _ _) hy⟩
  have h1 := hall hC hA hAa hi hd
  have h2 := card_le_card hsub
  have h3 := card_erase_add_one hb
  have h4 := card_erase_add_one hx
  have h5 := hB.2.2
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have := hmin _ ⟨hi, hd, by omega⟩ (hY.mono_left (erase_subset _ _)) (by
    rw [heq]
    exact fun y hy => mem_erase.2 ⟨fun h => hxX (h ▸ hy), hX hy⟩)
  omega

/-- Edge count of a minimal witness: `e(B, N_A(B)) ≥ 2|B| - |X|`. -/
theorem minimal_edge_count (hC : Cap G a) (hA : Indep G A) (hAa : A.card = a)
    (hB : Tight G A B) (hY : Disjoint B Y) (hX : X ⊆ NA G A B)
    (hmin : ∀ B', Tight G A B' → Disjoint B' Y → X ⊆ NA G A B' → B.card ≤ B'.card) :
    2 * B.card ≤ ∑ x ∈ NA G A B, (B.filter (G.Adj x)).card + X.card := by
  have h1 : ∑ x ∈ NA G A B, 2 ≤ ∑ x ∈ NA G A B,
      ((B.filter (G.Adj x)).card + if x ∈ X then 1 else 0) := by
    refine sum_le_sum fun x hx => ?_
    split_ifs with h
    · obtain ⟨-, b, hb, hxb⟩ := mem_NA.1 hx
      have : 1 ≤ (B.filter (G.Adj x)).card := card_pos.2 ⟨b, mem_filter.2 ⟨hb, hxb⟩⟩
      omega
    · exact minimal_two_neighbours hC hA hAa hB hY hX hmin hx h
  rw [sum_add_distrib, sum_const, smul_eq_mul, hB.2.2, sum_ite_mem, inter_eq_right.2 hX] at h1
  simpa [mul_comm] using h1

end tight

/-! ## The failed implications, on the critical graph `C₅` -/

theorem ramsey_three_one : classicalRamsey 3 1 = 1 := by
  obtain ⟨n, G, -, h2, h3⟩ := exists_critical 0
  rcases n with _ | n
  · simpa using h3.symm
  · have := h2 {0} (by simp [Indep])
    simp at this

/-- `R(3,b+2) ≤ R(3,b+1) + b + 2`. -/
theorem ramsey_step (b : ℕ) : classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + (b + 2) := by
  classical
  obtain ⟨n, G, h1, h2, h3⟩ := exists_critical (b + 1)
  rcases n with _ | n
  · change _ = classicalRamsey 3 (b + 2) at h3
    omega
  have h4 := critical_expansion (S := {0}) (b := b) h1 h2 (by simpa using h3) (by simp [Indep])
    (by simp; omega)
  have h5 : (nbrs G {(0 : Fin (n + 1))}).card ≤ b + 1 := h2 _ (by
    intro x hx y hy h
    simp only [nbrs, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hx hy
    exact h1 0 x y hx h hy)
  rw [card_singleton] at h4
  change classicalRamsey 3 (b + 2) ≤ _ at h4
  omega

theorem ramsey_three_two : classicalRamsey 3 2 = 3 := by
  have h1 := ramsey_step 0
  have h3 := ramsey_three_one
  have h4 := card_lt_ramsey (V := Fin 2) (G := ⊤) (a := 1) (by unfold TF; decide)
    (by unfold Cap Indep; decide)
  simp at h1 h4
  omega

theorem ramsey_three_three : classicalRamsey 3 3 = 6 := by
  have h1 := ramsey_step 1
  have h2 := ramsey_three_two
  have h3 := card_lt_ramsey cyc5_tf cyc5_cap
  simp at h1 h3
  omega

instance {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj] (A B : Finset (Fin 5)) :
    Decidable (Tight G A B) := by unfold Tight Indep; infer_instance

/-- **Failed implications.** `C₅` is a critical `(3,3)`-graph with gap `R(3,3) - R(3,2) = 3`. With
`A = {0,2}`: the tight sets `{3}` and `{4}` are adjacent, so tight sets need not be compatible; and for
`X = {0}`, `Y = {4}`, below the gap, the only tight witness is `{1,3}`, so single-vertex exchanges
do not suffice. Nothing asymptotic follows. -/
theorem c5_failures : Fintype.card (Fin 5) + 1 = classicalRamsey 3 3 ∧
    classicalRamsey 3 3 = classicalRamsey 3 2 + 3 ∧ TF cyc5 ∧ Cap cyc5 2 ∧ Indep cyc5 {0, 2} ∧
    (Tight cyc5 {0, 2} {3} ∧ Tight cyc5 {0, 2} {4} ∧ cyc5.Adj 3 4) ∧
    ∀ B, Tight cyc5 {0, 2} B ∧ Disjoint B {4} ∧ {0} ⊆ NA cyc5 {0, 2} B ↔ B = {1, 3} := by
  refine ⟨by rw [ramsey_three_three]; rfl, by rw [ramsey_three_three, ramsey_three_two], cyc5_tf,
    cyc5_cap, by unfold Indep; decide, by decide +kernel, by decide +kernel⟩

end Erdos544.Blocker

#print axioms Erdos544.Blocker.resilient_of_critical
#print axioms Erdos544.Blocker.gap_le_blocker
#print axioms Erdos544.Blocker.critical_expansion
#print axioms Erdos544.Blocker.gap_le_active_degree
#print axioms Erdos544.Blocker.gap_le_of_few
#print axioms Erdos544.Blocker.eventually_many_max
#print axioms Erdos544.Blocker.resilient_iff_mixed
#print axioms Erdos544.Blocker.conflict_le
#print axioms Erdos544.Blocker.compatible_closure
#print axioms Erdos544.Blocker.minimal_edge_count
#print axioms Erdos544.Blocker.c5_failures
