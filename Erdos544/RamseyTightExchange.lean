import Erdos544.RamseyTargetFrontier

/-!
# Tight exchanges at a maximum independent set, and blockers

Fix a *maximum-cardinality* independent set `A` of `G` (`IsMax`; not inclusion-maximal). An
independent `B` outside `A` is tight if its trace `tr G A B = N(B) ∩ A` has exactly `|B|` elements.
Tight sets are the same thing as maximum independent sets (`maxEquiv`), and vertex sets `T ⊆ V`
meeting all maximum independent sets are described by them (`blocks_iff`, `blocks_anchor_iff`).
Such a `T` in a critical `(3,k+1)`-graph bounds `R(3,k+1) - R(3,k)`. No bound on the size of `T`
better than the minimum degree plus one is proved here.
-/

namespace Erdos544.Exchange

open Finset SimpleGraph Erdos544.Ext Erdos544.Cover Erdos544.Frontier
open Filter (atTop)

variable {V : Type*}

/-- Maximum-cardinality independent set. -/
def IsMax (G : SimpleGraph V) (A : Finset V) : Prop := Indep G A ∧ Cap G A.card

/-- `T` meets every maximum independent set. -/
def Blocks (G : SimpleGraph V) (T : Finset V) : Prop := ∀ S, IsMax G S → ∃ t ∈ T, t ∈ S

open Classical in
/-- Trace: the neighbours of `B` inside `A`. -/
noncomputable def tr (G : SimpleGraph V) (A B : Finset V) : Finset V :=
  A.filter fun a => ∃ b ∈ B, G.Adj a b

theorem mem_tr {G : SimpleGraph V} {A B : Finset V} {a : V} :
    a ∈ tr G A B ↔ a ∈ A ∧ ∃ b ∈ B, G.Adj a b := by simp [tr]

theorem tr_subset {G : SimpleGraph V} {A B : Finset V} : tr G A B ⊆ A :=
  fun _ h => (mem_tr.1 h).1

theorem tr_mono {G : SimpleGraph V} {A B C : Finset V} (h : B ⊆ C) : tr G A B ⊆ tr G A C :=
  fun _ hx => mem_tr.2 ⟨(mem_tr.1 hx).1, (mem_tr.1 hx).2.imp fun _ hb => ⟨h hb.1, hb.2⟩⟩

/-- Tight outside set: disjoint from `A`, independent, zero defect. -/
def Tight (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ Indep G B ∧ (tr G A B).card = B.card

variable [DecidableEq V] {G : SimpleGraph V} {A B C S T U : Finset V}

/-- Remove the trace of `B` from `A` and add `B`. -/
noncomputable def exch (G : SimpleGraph V) (A B : Finset V) : Finset V := (A \ tr G A B) ∪ B

theorem tr_union : tr G A (B ∪ C) = tr G A B ∪ tr G A C := by
  ext x
  simp only [mem_tr, mem_union, or_and_right, exists_or, and_or_left]

theorem tr_inter_subset : tr G A (B ∩ C) ⊆ tr G A B ∩ tr G A C :=
  subset_inter (tr_mono inter_subset_left) (tr_mono inter_subset_right)

/-! ## The exchange -/

theorem exch_indep (hA : Indep G A) (hB : Indep G B) : Indep G (exch G A B) := by
  have key : ∀ x ∈ A \ tr G A B, ∀ y ∈ B, ¬ G.Adj x y := fun x hx y hy h =>
    (mem_sdiff.1 hx).2 (mem_tr.2 ⟨(mem_sdiff.1 hx).1, y, hy, h⟩)
  intro x hx y hy h
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact hA x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1 h
  · exact key x hx y hy h
  · exact key y hy x hx h.symm
  · exact hB x hx y hy h

theorem exch_card (hd : Disjoint A B) :
    (exch G A B).card + (tr G A B).card = A.card + B.card := by
  have h1 := card_union_of_disjoint (hd.mono_left (sdiff_subset (t := tr G A B)))
  have h2 := card_sdiff_add_card_eq_card (tr_subset (G := G) (A := A) (B := B))
  unfold exch
  omega

/-- Hall inequality at a maximum independent set. -/
theorem card_le_tr (hA : IsMax G A) (hd : Disjoint A B) (hB : Indep G B) :
    B.card ≤ (tr G A B).card := by
  have h1 := hA.2 _ (exch_indep hA.1 hB)
  have h2 := exch_card (G := G) hd
  omega

omit [DecidableEq V] in
theorem IsMax.of_card (hA : IsMax G A) (hS : Indep G S) (h : S.card = A.card) : IsMax G S :=
  ⟨hS, h ▸ hA.2⟩

omit [DecidableEq V] in
theorem IsMax.card_eq (hA : IsMax G A) (hS : IsMax G S) : S.card = A.card :=
  le_antisymm (hA.2 S hS.1) (hS.2 A hA.1)

theorem exch_sdiff (hd : Disjoint A B) : exch G A B \ A = B := by
  ext x
  have := fun h : x ∈ A => Finset.disjoint_left.1 hd h
  simp only [exch, mem_sdiff, mem_union]
  tauto

theorem Tight.isMax (hA : IsMax G A) (h : Tight G A B) : IsMax G (exch G A B) :=
  hA.of_card (exch_indep hA.1 h.2.1) (by
    have := exch_card (G := G) h.1
    have := h.2.2
    omega)

/-- **Maximum independent sets are exactly the tight exchanges.** -/
theorem isMax_iff (hA : IsMax G A) :
    IsMax G S ↔ Tight G A (S \ A) ∧ S = exch G A (S \ A) := by
  constructor
  · intro hS
    have hd : Disjoint A (S \ A) := disjoint_sdiff
    have hi : Indep G (S \ A) := indep_subset hS.1 sdiff_subset
    have hsub : S ⊆ exch G A (S \ A) := by
      intro x hx
      by_cases hxA : x ∈ A
      · refine mem_union_left _ (mem_sdiff.2 ⟨hxA, fun h => ?_⟩)
        obtain ⟨-, b, hb, hxb⟩ := mem_tr.1 h
        exact hS.1 x hx b (mem_sdiff.1 hb).1 hxb
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxA⟩)
    have heq := eq_of_subset_of_card_le hsub (hS.2 _ (exch_indep hA.1 hi))
    refine ⟨⟨hd, hi, ?_⟩, heq⟩
    have h1 := exch_card (G := G) hd
    rw [← heq, hA.card_eq hS] at h1
    omega
  · rintro ⟨h, he⟩
    rw [he]
    exact h.isMax hA

/-- The bijection `B ↦ (A \ N_A(B)) ∪ B`, with inverse `S ↦ S \ A`. -/
noncomputable def maxEquiv (hA : IsMax G A) : {B // Tight G A B} ≃ {S // IsMax G S} where
  toFun B := ⟨exch G A B.1, B.2.isMax hA⟩
  invFun S := ⟨S.1 \ A, ((isMax_iff hA).1 S.2).1⟩
  left_inv B := Subtype.ext (exch_sdiff B.2.1)
  right_inv S := Subtype.ext ((isMax_iff hA).1 S.2).2.symm

/-! ## Blockers -/

/-- **Unrestricted blocker criterion.** `T` may contain vertices outside `A`. -/
theorem blocks_iff (hA : IsMax G A) : Blocks G T ↔
    ∀ B, Tight G A B → (∃ t ∈ T, t ∈ B) ∨ ∃ t ∈ T, t ∈ A ∧ t ∉ tr G A B := by
  constructor
  · intro h B hB
    obtain ⟨t, ht, hS⟩ := h _ (hB.isMax hA)
    rcases mem_union.1 hS with h' | h'
    · exact Or.inr ⟨t, ht, mem_sdiff.1 h'⟩
    · exact Or.inl ⟨t, ht, h'⟩
  · intro h S hS
    obtain ⟨h1, h2⟩ := (isMax_iff hA).1 hS
    rw [h2]
    rcases h _ h1 with ⟨t, ht, h'⟩ | ⟨t, ht, h'⟩
    · exact ⟨t, ht, mem_union_right _ h'⟩
    · exact ⟨t, ht, mem_union_left _ (mem_sdiff.2 h')⟩

/-- **One anchor.** `{a} ∪ U` with `a ∈ A`, `U` outside `A`: `U` must meet every tight set whose
trace contains `a`. Optimal blockers need not have this form. -/
theorem blocks_anchor_iff (hA : IsMax G A) {a : V} (ha : a ∈ A) (hU : Disjoint A U) :
    Blocks G (insert a U) ↔ ∀ B, Tight G A B → a ∈ tr G A B → ∃ u ∈ U, u ∈ B := by
  rw [blocks_iff hA]
  refine forall_congr' fun B => forall_congr' fun hB => ?_
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h, h'⟩) haB
    · rcases mem_insert.1 ht with rfl | ht
      · exact absurd h (Finset.disjoint_left.1 hB.1 ha)
      · exact ⟨t, ht, h⟩
    · rcases mem_insert.1 ht with rfl | ht
      · exact absurd haB h'
      · exact absurd ht (Finset.disjoint_left.1 hU h)
  · intro h
    by_cases haB : a ∈ tr G A B
    · obtain ⟨u, hu, h'⟩ := h haB
      exact Or.inl ⟨u, mem_insert_of_mem hu, h'⟩
    · exact Or.inr ⟨a, mem_insert_self _ _, ha, haB⟩

/-! ## Overlap, conflict and the compatible lattice -/

/-- Exact overlap identity for two tight sets; no independence of the union. -/
theorem Tight.overlap (hB : Tight G A B) (hC : Tight G A C) :
    (B ∪ C).card + (B ∩ C).card =
      (tr G A (B ∪ C)).card + (tr G A B ∩ tr G A C).card := by
  rw [card_union_add_card_inter, tr_union, card_union_add_card_inter, hB.2.2, hC.2.2]

/-- **Deletion conflict.** If deleting `U` makes `B ∪ C` independent, then `U` pays for the common
trace. In particular this bounds every vertex cover of the edges between `B` and `C`. -/
theorem Tight.conflict (hA : IsMax G A) (hB : Tight G A B) (hC : Tight G A C)
    (hi : Indep G ((B ∪ C) \ U)) :
    (tr G A B ∩ tr G A C).card ≤ (B ∩ C).card + U.card := by
  have h1 := hB.overlap hC
  have h2 := card_le_tr hA ((disjoint_union_right.2 ⟨hB.1, hC.1⟩).mono_right sdiff_subset) hi
  have h3 := card_le_card (tr_mono (G := G) (A := A) (sdiff_subset (s := B ∪ C) (t := U)))
  have h4 := card_le_card_sdiff_add_card (s := B ∪ C) (t := U)
  omega

/-- **Compatible lattice.** If `B ∪ C` is independent then `B ∪ C` and `B ∩ C` are tight and the
trace commutes with the intersection. -/
theorem Tight.lattice (hA : IsMax G A) (hB : Tight G A B) (hC : Tight G A C)
    (hi : Indep G (B ∪ C)) :
    Tight G A (B ∪ C) ∧ Tight G A (B ∩ C) ∧ tr G A (B ∩ C) = tr G A B ∩ tr G A C := by
  have hdU : Disjoint A (B ∪ C) := disjoint_union_right.2 ⟨hB.1, hC.1⟩
  have hdI : Disjoint A (B ∩ C) := hB.1.mono_right inter_subset_left
  have hiI : Indep G (B ∩ C) := indep_subset hB.2.1 inter_subset_left
  have h1 := hB.overlap hC
  have h2 := card_le_tr hA hdU hi
  have h3 := card_le_tr hA hdI hiI
  have h4 := card_le_card (tr_inter_subset (G := G) (A := A) (B := B) (C := C))
  exact ⟨⟨hdU, hi, by omega⟩, ⟨hdI, hiI, by omega⟩,
    eq_of_subset_of_card_le tr_inter_subset (by omega)⟩

/-! ## Minimal exchanges covering an anchor -/

/-- Inclusion-minimal tight set whose trace contains `a`. -/
def MinCover (G : SimpleGraph V) (A : Finset V) (a : V) (B : Finset V) : Prop :=
  (Tight G A B ∧ a ∈ tr G A B) ∧ ∀ C ⊆ B, Tight G A C → a ∈ tr G A C → C = B

omit [DecidableEq V] in
theorem exists_minCover {a : V} (hB : Tight G A B) (ha : a ∈ tr G A B) :
    ∃ C ⊆ B, MinCover G A a C := by
  classical
  obtain ⟨C, hC, hmin⟩ := (B.powerset.filter fun C => Tight G A C ∧ a ∈ tr G A C).exists_min_image
    card ⟨B, by simp [hB, ha]⟩
  simp only [mem_filter, mem_powerset] at hC hmin
  exact ⟨C, hC.1, hC.2, fun D hD h1 h2 =>
    eq_of_subset_of_card_le hD (hmin D ⟨hD.trans hC.1, h1, h2⟩)⟩

/-- **Distinct minimal exchanges at one anchor are incompatible.** -/
theorem MinCover.eq_of_compatible (hA : IsMax G A) {a : V} (hB : MinCover G A a B)
    (hC : MinCover G A a C) (hi : Indep G (B ∪ C)) : B = C := by
  obtain ⟨-, h2, h3⟩ := hB.1.1.lattice hA hC.1.1 hi
  have ha : a ∈ tr G A (B ∩ C) := h3 ▸ mem_inter.2 ⟨hB.1.2, hC.1.2⟩
  exact (hB.2 _ inter_subset_left h2 ha).symm.trans (hC.2 _ inter_subset_right h2 ha)

/-- Only minimal exchanges need to be met. -/
theorem blocks_anchor_min_iff (hA : IsMax G A) {a : V} (ha : a ∈ A) (hU : Disjoint A U) :
    Blocks G (insert a U) ↔ ∀ B, MinCover G A a B → ∃ u ∈ U, u ∈ B := by
  rw [blocks_anchor_iff hA ha hU]
  constructor
  · exact fun h B hB => h B hB.1.1 hB.1.2
  · intro h B hB haB
    obtain ⟨C, hCB, hC⟩ := exists_minCover hB haB
    obtain ⟨u, hu, huC⟩ := h C hC
    exact ⟨u, hu, hCB huC⟩

/-- **Disjoint packing blocks.** There is a family of pairwise disjoint, pairwise incompatible
minimal exchanges at `a` whose union, with `a`, meets all maximum independent sets. -/
theorem exists_packing [Fintype V] (hA : IsMax G A) {a : V} (ha : a ∈ A) :
    ∃ F : Finset (Finset V), (∀ B ∈ F, MinCover G A a B) ∧
      (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C ∧ ¬ Indep G (B ∪ C)) ∧
      Blocks G (insert a (F.biUnion id)) := by
  classical
  obtain ⟨F, hF, hmax⟩ := ((univ : Finset (Finset (Finset V))).filter fun F =>
    (∀ B ∈ F, MinCover G A a B) ∧ ∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C).exists_max_image card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hF hmax
  refine ⟨F, hF.1, fun B hB C hC hne => ⟨hF.2 B hB C hC hne, fun hi =>
    hne ((hF.1 B hB).eq_of_compatible hA (hF.1 C hC) hi)⟩, ?_⟩
  refine (blocks_anchor_min_iff hA ha ?_).2 fun B hB => ?_
  · exact (disjoint_biUnion_right _ _ _).2 fun B hB => (hF.1 B hB).1.1.1
  · by_contra hno
    have hdis : ∀ C ∈ F, Disjoint B C := fun C hC => Finset.disjoint_left.2 fun x hxB hxC =>
      hno ⟨x, mem_biUnion.2 ⟨C, hC, hxC⟩, hxB⟩
    have hne : B.Nonempty := by
      obtain ⟨-, b, hb, -⟩ := mem_tr.1 hB.1.2
      exact ⟨b, hb⟩
    have hBF : B ∉ F := fun h => hne.ne_empty (disjoint_self_iff_empty B |>.1 (hdis B h))
    have := hmax (insert B F) ⟨fun C hC => by
      rcases mem_insert.1 hC with rfl | hC
      · exact hB
      · exact hF.1 C hC, fun C hC D hD hCD => by
      rcases mem_insert.1 hC with hC' | hC' <;> rcases mem_insert.1 hD with hD' | hD'
      · exact absurd (hC'.trans hD'.symm) hCD
      · exact hC' ▸ hdis D hD'
      · exact hD' ▸ (hdis C hC').symm
      · exact hF.2 C hC' D hD' hCD⟩
    rw [card_insert_of_notMem hBF] at this
    omega

/-! ## Triangle-free graphs: singleton traces -/

/-- **At most one outside vertex has trace exactly `{a}`.** -/
theorem singleton_unique (hG : TF G) (hA : IsMax G A) {a x y : V} (hx : x ∉ A) (hy : y ∉ A)
    (h1 : tr G A {x} = {a}) (h2 : tr G A {y} = {a}) : x = y := by
  by_contra hne
  have hax : G.Adj a x := by
    simpa using (mem_tr.1 (h1 ▸ mem_singleton_self a : a ∈ tr G A {x})).2
  have hay : G.Adj a y := by
    simpa using (mem_tr.1 (h2 ▸ mem_singleton_self a : a ∈ tr G A {y})).2
  have hi : Indep G ({x} ∪ {y}) := by
    intro u hu v hv huv
    simp only [mem_union, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv.ne rfl
    · exact hG _ _ _ hax huv hay
    · exact hG _ _ _ hay huv hax
    · exact huv.ne rfl
  have h := card_le_tr hA (by simp [hx, hy]) hi
  rw [tr_union, h1, h2, union_self, card_singleton,
    card_union_of_disjoint (by simpa using hne)] at h
  simp at h

open Classical in
/-- At most `|A|` outside vertices have exactly one neighbour in `A`. -/
theorem card_singleton_le [Fintype V] (hG : TF G) (hA : IsMax G A) :
    (univ.filter fun x => x ∉ A ∧ (tr G A {x}).card = 1).card ≤ A.card := by
  have h : ∀ x ∈ univ.filter (fun x => x ∉ A ∧ (tr G A {x}).card = 1),
      ∃ a ∈ A, tr G A {x} = {a} := by
    intro x hx
    obtain ⟨a, ha⟩ := card_eq_one.1 (mem_filter.1 hx).2.2
    exact ⟨a, tr_subset (ha ▸ mem_singleton_self a), ha⟩
  choose! f hf hf' using h
  refine card_le_card_of_injOn f hf fun x hx y hy hxy => ?_
  exact singleton_unique hG hA (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1 (hf' x hx)
    (hxy ▸ hf' y hy)

/-! ## Ramsey bridge -/

section ramsey
variable [Fintype V] {k : ℕ}

omit [DecidableEq V] in
/-- A critical `(3,k+1)`-graph has independence number exactly `k`. -/
theorem critical_isMax (hk : 1 ≤ k) (hG : TF G) (hC : Cap G k)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) (hS : Indep G S) :
    IsMax G S ↔ S.card = k := by
  refine ⟨fun h => le_antisymm (hC S hS) ?_, fun h => ⟨hS, h ▸ hC⟩⟩
  by_contra hlt
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have h1 := card_lt_ramsey hG (a := b) fun I hI => (h.2 I hI).trans (by omega)
  have h2 : classicalRamsey 3 (b + 1) + 1 ≤ classicalRamsey 3 (b + 1 + 1) := by
    obtain ⟨n, G', g1, g2, g3⟩ := exists_critical b
    have := card_lt_ramsey (V := Fin n ⊕ Fin 1) (a := b + 1)
      (port_tf (P := fun _ => (∅ : Finset (Fin n))) g1 (H := (⊥ : SimpleGraph (Fin 1)))
        (fun _ _ _ h => h.elim) (fun _ x hx => absurd hx (notMem_empty x)) (fun _ _ h => h.elim)) (by
      rw [cap_ext_iff]
      intro I J hI _ _
      have h3 := g2 I hI
      have h4 : J.card ≤ 1 := by simpa using J.card_le_univ
      omega)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  omega

omit [DecidableEq V] in
/-- **Blocker bridge.** A blocker of the larger critical graph bounds the gap from above. -/
theorem blocker_gap (hk : 1 ≤ k) (hG : TF G) (hC : Cap G k)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) (hT : Blocks G T) :
    classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + T.card := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have := delete_ramsey (b := b) hG T fun I hI hd => by
    by_contra hlt
    obtain ⟨t, ht, htI⟩ := hT I ⟨hI, fun J hJ => (hC J hJ).trans (by omega)⟩
    exact Finset.disjoint_left.1 hd htI ht
  omega

/-- **Anchored bridge**: `U` meets all minimal exchanges at `a`, so the gap is at most `1 + |U|`. -/
theorem anchored_gap (hk : 1 ≤ k) (hG : TF G) (hC : Cap G k)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) (hA : IsMax G A) {a : V} (ha : a ∈ A)
    (hU : Disjoint A U) (h : ∀ B, MinCover G A a B → ∃ u ∈ U, u ∈ B) :
    classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + 1 + U.card := by
  have := blocker_gap hk hG hC hn ((blocks_anchor_min_iff hA ha hU).2 h)
  have := card_insert_le a U
  omega

/-- **Forced packing** (unconditional). At every vertex `a` of every maximum independent set of every
critical `(3,k+1)`-graph there are pairwise disjoint, pairwise incompatible minimal exchanges with
at least `R(3,k+1) - R(3,k) - 1` vertices in total. -/
theorem forced_packing (hk : 1 ≤ k) (hG : TF G) (hC : Cap G k)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) (hA : IsMax G A) {a : V} (ha : a ∈ A) :
    ∃ F : Finset (Finset V), (∀ B ∈ F, MinCover G A a B) ∧
      (∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C ∧ ¬ Indep G (B ∪ C)) ∧
      classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + 1 + ∑ B ∈ F, B.card := by
  obtain ⟨F, h1, h2, h3⟩ := exists_packing hA ha
  refine ⟨F, h1, h2, ?_⟩
  have h4 := blocker_gap hk hG hC hn h3
  have h5 := card_insert_le a (F.biUnion id)
  have h6 : (F.biUnion id).card ≤ ∑ B ∈ F, B.card := card_biUnion_le
  omega

end ramsey

/-! ## Asymptotic bridge to the upper frontier -/

/-- Exchange form of the upper obligation. Open; not inhabited here. -/
def G_SMALL_EXCHANGE_BLOCKER : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (A T : Finset (Fin n)),
    n + 1 = classicalRamsey 3 (k + 1) ∧ TF G ∧ Cap G k ∧ IsMax G A ∧ (T.card : ℝ) ≤ ε * k ∧
    ∀ B, Tight G A B → (∃ t ∈ T, t ∈ B) ∨ ∃ t ∈ T, t ∈ A ∧ t ∉ tr G A B

/-- The exchange form implies the frontier field. The converse is not claimed: `UpperWitness` does
not record that its host has independence number at most `k`. -/
theorem smallTransversal_of_exchange (h : G_SMALL_EXCHANGE_BLOCKER) :
    G_EVENTUAL_SMALL_TRANSVERSAL := by
  intro ε hε
  filter_upwards [h ε hε] with k hk
  obtain ⟨n, G, A, T, hn, hG, hC, hA, hT, hB⟩ := hk
  refine ⟨⟨n, G, T, hn, hG, fun I hI hc hd => ?_⟩, hT⟩
  obtain ⟨t, ht, htI⟩ := (blocks_iff hA).2 hB I ⟨hI, hc ▸ hC⟩
  exact Finset.disjoint_left.1 hd htI ht

/-- Conditional bridge to part ii. -/
theorem partII_of_exchange (h : G_SMALL_EXCHANGE_BLOCKER) : ErdosPartII :=
  partII_of_frontier (smallTransversal_of_exchange h)

end Erdos544.Exchange
