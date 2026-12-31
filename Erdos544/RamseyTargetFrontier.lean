import Erdos544.RamseyEdgeSurgery
import Erdos544.RamseyFractionalBarrier
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Erdős 544: typed frontier for the two source targets

`ErdosPartI`, `ErdosPartII` are the propositions of `erdos_544.parts.i` and `erdos_544.parts.ii`
in `formal-conjecture.lean`, with `classicalRamsey` the textual copy from
`Erdos544.RamseyExtensionProfile`. **No frontier is inhabited here.** Every theorem that
concludes a source target takes a frontier as an explicit hypothesis.
-/

namespace Erdos544.Frontier

open Finset SimpleGraph Filter Asymptotics
open Erdos544.Ext Erdos544.Deficit Erdos544.Cover Erdos544.Surgery

/-! ## The source targets -/

/-- `erdos_544.parts.i`. -/
def ErdosPartI : Prop :=
  Tendsto (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
    (SimpleGraph.classicalRamsey 3 k : ℝ)) atTop atTop

/-- `erdos_544.parts.ii` (the source says "prove or disprove"). -/
def ErdosPartII : Prop :=
  (fun k : ℕ ↦ (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ) -
    (SimpleGraph.classicalRamsey 3 k : ℝ)) =o[atTop] (fun k : ℕ ↦ (k : ℝ))

/-- Both source statements, as stated there. -/
def ErdosTarget : Prop := ErdosPartI ∧ ErdosPartII

/-! ## Finite bridges -/

section finite
variable {V W : Type*}

/-- `R(3,a+1) ≤ R(3,a+2)`. -/
theorem ramsey_mono (a : ℕ) : classicalRamsey 3 (a + 1) ≤ classicalRamsey 3 (a + 2) := by
  obtain ⟨n, G, h1, h2, h3⟩ := exists_critical a
  have := card_lt_ramsey (a := a + 1) h1 (fun A hA => (h2 A hA).trans (Nat.le_succ a))
  rw [Fintype.card_fin] at this
  exact h3 ▸ this

/-- **Transversal bridge.** If every independent set missing `T` has at most `b` vertices, then
`|V| < R(3,b+1) + |T|`. -/
theorem delete_ramsey [Fintype V] {G : SimpleGraph V} (hG : TF G) {b : ℕ}
    (T : Finset V) (h : ∀ I, Indep G I → Disjoint I T → I.card ≤ b) :
    Fintype.card V < classicalRamsey 3 (b + 1) + T.card := by
  classical
  have h1 := card_lt_ramsey (V := {v // v ∉ T}) (G := G.comap Subtype.val) (a := b) (hG.comap _)
    (by
      intro A hA
      rw [← card_map (Function.Embedding.subtype fun v => v ∉ T)]
      refine h _ ?_ ?_
      · intro p hp q hq
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hp
        obtain ⟨v, hv, rfl⟩ := mem_map.1 hq
        exact hA u hu v hv
      · rw [Finset.disjoint_left]
        intro p hp
        obtain ⟨u, -, rfl⟩ := mem_map.1 hp
        exact u.2)
  have h2 := Fintype.card_subtype_compl (fun v => v ∈ T)
  rw [Fintype.card_coe] at h2
  have h3 := T.card_le_univ
  omega

/-- **Criticality avoids independent ports.** In a critical graph every independent set `P` is
missed by some independent set of full size `a`. -/
theorem critical_avoid [Fintype V] {G : SimpleGraph V} {a : ℕ} (hG : TF G) (hC : Cap G a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) {P : Finset V} (hP : Indep G P) :
    ∃ I, Indep G I ∧ I.card = a ∧ Disjoint I P := by
  classical
  by_contra hno
  have h1 := card_lt_ramsey (V := V ⊕ Fin 1) (a := a)
    (port_tf (P := fun _ => P) hG (H := (⊥ : SimpleGraph (Fin 1))) (fun _ _ _ h => h.elim)
      (fun _ => hP) (fun _ _ h => h.elim)) (by
      rw [cap_ext_iff]
      intro I J hI _ hd
      have h2 := hC I hI
      rcases J.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
      · simpa using h2
      have h3 : J.card ≤ 1 := by simpa using J.card_le_univ
      have h4 : I.card ≠ a := fun h => hno ⟨I, hI, h, Finset.disjoint_left.2 fun v hv => hd v hv w hw⟩
      omega)
  rw [Fintype.card_sum, Fintype.card_fin] at h1
  omega

/-! ## Allowance-one surgery -/

/-- All checked data of an allowance-one edge surgery on a host with cap `a`. -/
structure ValidSurgery [DecidableEq V] (G F : SimpleGraph V) (H : SimpleGraph W)
    (P : W → Finset V) (a : ℕ) : Prop where
  le : F ≤ G
  host_tf : TF G
  host_cap : Cap G a
  gadget_tf : TF H
  port_indep : ∀ w, Indep F (P w)
  port_disj : ∀ x y, H.Adj x y → Disjoint (P x) (P y)
  old : OldTraces G H P (a + 1)
  new : NewTraces G F H P (a + 1)

section surgery
variable [DecidableEq V] {G F : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} {a : ℕ}

theorem ValidSurgery.gain [Fintype V] [Fintype W] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) :
    classicalRamsey 3 (a + 1) + Fintype.card W ≤ classicalRamsey 3 (a + 2) :=
  surgery_transfer (s := 1) hn h.host_tf h.le h.gadget_tf h.port_indep h.port_disj h.old h.new

/-- **Ports carry the earlier gaps.** For an independent gadget set `J` with `b + |J| = a + 1`,
the union of its ports has at least `R(3,a+1) - R(3,b+1)` vertices. -/
theorem ValidSurgery.port_telescope [Fintype V] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) {J : Finset W} (hJ : Indep H J) {b : ℕ}
    (hb : b + J.card = a + 1) :
    classicalRamsey 3 (a + 1) ≤ classicalRamsey 3 (b + 1) + (U P J).card := by
  have := delete_ramsey (b := b) h.host_tf (U P J) (fun I hI hd => by
    have := h.old I J hI hJ hd
    omega)
  omega

theorem indep_pair [DecidableEq W] {w z : W} (hwz : ¬ H.Adj w z) : Indep H {w, z} := by
  intro x hx y hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact SimpleGraph.irrefl _
  · exact hwz
  · exact fun h => hwz h.symm
  · exact SimpleGraph.irrefl _

/-- An independent set missing two non-adjacent ports has at most `a - 1` vertices. -/
theorem ValidSurgery.pair_hits (h : ValidSurgery G F H P a) {w z : W} (hne : w ≠ z)
    (hwz : ¬ H.Adj w z) {I : Finset V} (hI : Indep G I) (hd : Disjoint I (P w ∪ P z)) :
    I.card + 1 ≤ a := by
  classical
  have := h.old I {w, z} hI (indep_pair hwz) (by simpa [U] using hd)
  rw [card_pair hne] at this
  omega

/-- **Two non-adjacent ports together are at least as large as the previous gap.** -/
theorem ValidSurgery.prev_gap_le [Fintype V] {b : ℕ} (h : ValidSurgery G F H P (b + 1))
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2)) {w z : W} (hne : w ≠ z)
    (hwz : ¬ H.Adj w z) :
    classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + (P w ∪ P z).card := by
  have := delete_ramsey (b := b) h.host_tf (P w ∪ P z) (fun I hI hd => by
    have := h.pair_hits hne hwz hI hd
    omega)
  omega

/-- **Pair conflict.** On a critical host, the ports of two non-adjacent gadget vertices span a
host edge. Ports need not be independent in the host. -/
theorem ValidSurgery.pair_conflict [Fintype V] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) {w z : W} (hne : w ≠ z)
    (hwz : ¬ H.Adj w z) : ∃ u ∈ P w ∪ P z, ∃ v ∈ P w ∪ P z, G.Adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨I, h1, h2, h3⟩ := critical_avoid h.host_tf h.host_cap hn (P := P w ∪ P z) hno
  have := h.pair_hits hne hwz h1 h3
  omega

/-- If both ports are independent in the host, the edge runs between them. -/
theorem ValidSurgery.cross_conflict [Fintype V] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) {w z : W} (hne : w ≠ z)
    (hwz : ¬ H.Adj w z) (hw : Indep G (P w)) (hz : Indep G (P z)) :
    ∃ u ∈ P w, ∃ v ∈ P z, G.Adj u v := by
  obtain ⟨u, hu, v, hv, huv⟩ := h.pair_conflict hn hne hwz
  rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
  · exact absurd huv (hw u hu v hv)
  · exact ⟨u, hu, v, hv, huv⟩
  · exact ⟨v, hv, u, hu, huv.symm⟩
  · exact absurd huv (hz u hu v hv)

open Classical in
/-- Deleted neighbours of `u`. -/
noncomputable def delNbr [Fintype V] (G F : SimpleGraph V) (u : V) : Finset V :=
  univ.filter fun v => G.Adj u v ∧ ¬ F.Adj u v

open Classical in
/-- **Pooled deletion, independence bound.** Restricted family: ports are independent in the host,
every host edge between non-adjacent ports is deleted, ports have at most `r` vertices, at most `d`
edges are deleted at a vertex and at most `b` ports contain a vertex. The deleted edges may need
an arbitrarily large vertex cover. -/
theorem ValidSurgery.pooled_indep_le [Fintype V] [Fintype W] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hP : ∀ w, Indep G (P w))
    (hdel : ∀ w z, w ≠ z → ¬ H.Adj w z → ∀ u ∈ P w, ∀ v ∈ P z, G.Adj u v → ¬ F.Adj u v)
    {r d b : ℕ} (hr : ∀ w, (P w).card ≤ r) (hd : ∀ u, (delNbr G F u).card ≤ d)
    (hb : ∀ v, (univ.filter fun w => v ∈ P w).card ≤ b) : Cap H (1 + r * d * b) := by
  intro J hJ
  rcases J.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have hsub : J.erase w ⊆ ((P w).biUnion (delNbr G F)).biUnion
      fun v => univ.filter fun z => v ∈ P z := by
    intro z hz
    obtain ⟨hzw, hzJ⟩ := mem_erase.1 hz
    have hna := hJ w hw z hzJ
    obtain ⟨u, hu, v, hv, huv⟩ := h.cross_conflict hn hzw.symm hna (hP w) (hP z)
    exact mem_biUnion.2 ⟨v, mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, huv,
      hdel w z hzw.symm hna u hu v hv huv⟩⟩, mem_filter.2 ⟨mem_univ _, hv⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le_card_mul ((P w).biUnion (delNbr G F))
    (fun v => univ.filter fun z => v ∈ P z) b fun v _ => hb v
  have h3 := card_biUnion_le_card_mul (P w) (delNbr G F) d fun u _ => hd u
  have h4 := Nat.mul_le_mul_right b (h3.trans (Nat.mul_le_mul_right d (hr w)))
  have h5 := card_erase_add_one hw
  omega

open Classical in
/-- **Pooled deletion, gain bound**, independent of the host order and of the deletion cover. -/
theorem ValidSurgery.pooled_gain_lt [Fintype V] [Fintype W] (h : ValidSurgery G F H P a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hP : ∀ w, Indep G (P w))
    (hdel : ∀ w z, w ≠ z → ¬ H.Adj w z → ∀ u ∈ P w, ∀ v ∈ P z, G.Adj u v → ¬ F.Adj u v)
    {r d b : ℕ} (hr : ∀ w, (P w).card ≤ r) (hd : ∀ u, (delNbr G F u).card ≤ d)
    (hb : ∀ v, (univ.filter fun w => v ∈ P w).card ≤ b) :
    Fintype.card W < classicalRamsey 3 (2 + r * d * b) := by
  have := card_lt_ramsey h.gadget_tf (h.pooled_indep_le hn hP hdel hr hd hb)
  rwa [show 1 + r * d * b + 1 = 2 + r * d * b by omega] at this

end surgery

/-- A triangle-free graph on at least three vertices has a non-adjacent pair. -/
theorem exists_nonadj [Fintype W] {H : SimpleGraph W} (hH : TF H) (h3 : 3 ≤ Fintype.card W) :
    ∃ w z, w ≠ z ∧ ¬ H.Adj w z := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.1 h3
  by_contra hno
  push Not at hno
  exact hH x y z (hno x y hxy) (hno y z hyz) (hno x z hxz)

/-! ## Reduction to a replacement of a vertex cover, and the shielded star -/

theorem cap_congr {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (N : ℕ) :
    Cap G N ↔ Cap G' N := by
  have key : ∀ {A B : Type _} {G : SimpleGraph A} {G' : SimpleGraph B}, G ≃g G' → Cap G' N →
      Cap G N := by
    intro A B G G' e h X hX
    have := h (X.map e.toEquiv.toEmbedding) (by
      intro p hp q hq
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hp
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hq
      exact fun h' => hX u hu v hv (e.map_rel_iff.1 h'))
    rwa [card_map] at this
  constructor
  · intro h X hX
    have := h (X.map e.symm.toEquiv.toEmbedding) (by
      intro p hp q hq
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hp
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hq
      exact fun h' => hX u hu v hv (e.symm.map_rel_iff.1 h'))
    rwa [card_map] at this
  · exact key e

theorem tf_congr {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    TF G ↔ TF G' := by
  constructor
  · exact fun h u v w a b c => h (e.symm u) (e.symm v) (e.symm w) (e.symm.map_rel_iff.2 a)
      (e.symm.map_rel_iff.2 b) (e.symm.map_rel_iff.2 c)
  · exact fun h u v w a b c => h (e u) (e v) (e w) (e.map_rel_iff.2 a)
      (e.map_rel_iff.2 b) (e.map_rel_iff.2 c)

/-- The replacement graph: delete the vertices `C` of `G` and insert the retained patch `F[C]`
together with the gadget. -/
def coverReplacement (G F : SimpleGraph V) (H : SimpleGraph W) (R : V → W → Prop) (C : Finset V) :
    SimpleGraph (Outside (Function.Embedding.subtype fun v => v ∈ C) ⊕ ({v // v ∈ C} ⊕ W)) :=
  ext (exterior G _) (ext (F.comap (Function.Embedding.subtype fun v => v ∈ C)) H
    fun i w => R i.1 w) (fun b => Sum.elim (fun i => F.Adj b.1 i.1) (R b.1))

/-- **Cover reduction.** If `C` covers the deleted edges, surgery and replacement of `C` by
`C` plus the gadget have the same triangle and cap conditions. The exterior comes from `G`. -/
theorem cover_reduction {G F : SimpleGraph V} (hFG : F ≤ G) (C : Finset V)
    (hC : ∀ x y, G.Adj x y → ¬ F.Adj x y → x ∈ C ∨ y ∈ C) (H : SimpleGraph W)
    (R : V → W → Prop) :
    (TF (ext F H R) ↔ TF (coverReplacement G F H R C)) ∧
      ∀ N, Cap (ext F H R) N ↔ Cap (coverReplacement G F H R C) N := by
  obtain ⟨e⟩ := surgery_iso_patch hFG (Function.Embedding.subtype fun v => v ∈ C)
    (fun x y h h' => (hC x y h h').imp (fun h => ⟨⟨x, h⟩, rfl⟩) (fun h => ⟨⟨y, h⟩, rfl⟩)) H R
  exact ⟨tf_congr e, fun N => cap_congr e N⟩

/-- **Shielded star.** If the deleted star at `c` is non-empty and every port contains `c` or all
deleted leaves, the gadget is bipartite. -/
theorem shielded_star_bipartite {D : Finset V} {H : SimpleGraph W} {P : W → Finset V} {c : V}
    (hD : D.Nonempty) (hs : ∀ w, c ∈ P w ∨ D ⊆ P w)
    (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y)) : H.Colorable 2 := by
  classical
  obtain ⟨d, hdD⟩ := hD
  refine ⟨SimpleGraph.Coloring.mk (fun w => if c ∈ P w then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  have h := Finset.disjoint_left.1 (hd x y hxy)
  by_cases hx : c ∈ P x <;> by_cases hy : c ∈ P y <;> simp only [hx, hy, ite_true, ite_false]
  · exact absurd hy (h hx)
  · decide
  · decide
  · exact absurd ((hs y).resolve_left hy hdD) (h ((hs x).resolve_left hx hdD))

/-- The shielded star is a bipartite one-vertex replacement: `c` becomes `{c}` plus the gadget. -/
theorem shielded_star_reduction {G F : SimpleGraph V} {D : Finset V} {H : SimpleGraph W}
    {P : W → Finset V} {c : V} (h : StarDeletion G F c D) (hD : D.Nonempty)
    (hs : ∀ w, c ∈ P w ∨ D ⊆ P w) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y)) :
    H.Colorable 2 ∧ (TF (ext F H (portRel P)) ↔ TF (coverReplacement G F H (portRel P) {c})) ∧
      ∀ N, Cap (ext F H (portRel P)) N ↔ Cap (coverReplacement G F H (portRel P) {c}) N :=
  ⟨shielded_star_bipartite hD hs hd, cover_reduction h.le {c} (fun x y h1 h2 => by
    simpa using h.center x y h1 h2) H _⟩

end finite

/-! ## Typed certificates -/

/-- A critical `(3,k)`-host with a checked allowance-one surgery gaining at least `m` vertices. -/
structure LowerWitness (k m : ℕ) where
  n : ℕ
  g : ℕ
  G : SimpleGraph (Fin n)
  F : SimpleGraph (Fin n)
  H : SimpleGraph (Fin g)
  P : Fin g → Finset (Fin n)
  critical : n + 1 = classicalRamsey 3 k
  valid : ValidSurgery G F H P (k - 1)
  gain : m ≤ g

/-- A critical `(3,k+1)`-host with a set meeting all its independent `k`-sets. -/
structure UpperWitness (k : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  T : Finset (Fin n)
  critical : n + 1 = classicalRamsey 3 (k + 1)
  host_tf : TF G
  hits : ∀ I, Indep G I → I.card = k → ¬ Disjoint I T

/-- Finite bridge for part i. -/
theorem LowerWitness.gap {k m : ℕ} (hk : 1 ≤ k) (L : LowerWitness k m) :
    classicalRamsey 3 k + m ≤ classicalRamsey 3 (k + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have h := L.valid.gain (by simpa using L.critical)
  have := L.gain
  simp only [Fintype.card_fin, Nat.add_sub_cancel] at h
  change classicalRamsey 3 (a + 1) + m ≤ classicalRamsey 3 (a + 2)
  omega

/-- Finite bridge for part ii. -/
theorem UpperWitness.gap {k : ℕ} (hk : 1 ≤ k) (L : UpperWitness k) :
    classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + L.T.card := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have := delete_ramsey (b := b) L.host_tf L.T (fun I hI hd => by
    by_contra hlt
    obtain ⟨I', h1, h2⟩ := exists_subset_card_eq (show b + 1 ≤ I.card by omega)
    exact L.hits I' (indep_subset hI h1) h2 (hd.mono_left h1))
  have h2 := L.critical
  simp only [Fintype.card_fin] at this
  omega

/-- **A lower witness is an upper witness one step earlier.** Two non-adjacent ports hit all
independent sets of size `k - 1`. -/
def LowerWitness.toUpper {b m : ℕ} (L : LowerWitness (b + 2) m) {w z : Fin L.g} (hne : w ≠ z)
    (hwz : ¬ L.H.Adj w z) : UpperWitness (b + 1) where
  n := L.n
  G := L.G
  T := L.P w ∪ L.P z
  critical := L.critical
  host_tf := L.valid.host_tf
  hits := fun I hI hc hd => by
    have := L.valid.pair_hits hne hwz hI hd
    omega

/-- Every non-adjacent pair of ports has at least as many vertices as the previous gap. -/
theorem LowerWitness.prev_gap {b m : ℕ} (L : LowerWitness (b + 2) m) {w z : Fin L.g}
    (hne : w ≠ z) (hwz : ¬ L.H.Adj w z) :
    classicalRamsey 3 (b + 2) ≤ classicalRamsey 3 (b + 1) + (L.P w ∪ L.P z).card :=
  L.valid.prev_gap_le (by simpa using L.critical) hne hwz

/-- The path `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) := ofEdges [(0, 1), (1, 2)]
instance : DecidableRel path3.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

theorem path3_tf : TF path3 := by unfold TF; decide
theorem path3_cap : Cap path3 2 := by unfold Cap Indep; decide +kernel
theorem path3_pair : ∀ x y : Fin 3, x ≠ y → ¬ path3.Adj x y →
    (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by decide
theorem path3_mid : ∀ x y : Fin 3, path3.Adj x y → x = 1 ∨ y = 1 := by decide

/-- Inhabitation check, gain 3, for every `k ≥ 2` (this gap is prior art, not a new bound). -/
theorem lowerWitness_three (k : ℕ) (hk : 2 ≤ k) : Nonempty (LowerWitness k 3) := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, G, hG, hC, hn⟩ := exists_critical a
  have h1 := ramsey_ge a (by omega)
  let v : Fin n := ⟨0, by omega⟩
  let P : Fin 3 → Finset (Fin n) := ![univ.filter (G.Adj v), ∅, {v}]
  have hmain : ∀ M, Indep G M → M.card = a → (M ∩ (univ.filter (G.Adj v) ∪ {v})).Nonempty := by
    intro M hM hMa
    by_contra hno
    have hno' : ∀ x ∈ M, ¬ G.Adj v x ∧ x ≠ v := fun x hx =>
      ⟨fun h => hno ⟨x, mem_inter.2 ⟨hx, by simp [h]⟩⟩, fun h => hno ⟨x, mem_inter.2 ⟨hx, by simp [h]⟩⟩⟩
    have h2 := hC (insert v M) (by
      intro x hx y hy
      rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
      · rw [hx, hy]; exact SimpleGraph.irrefl _
      · rw [hx]; exact (hno' y hy).1
      · rw [hy]; exact fun h => (hno' x hx).1 h.symm
      · exact hM x hx y hy)
    rw [card_insert_of_notMem fun h => (hno' v h).2 rfl] at h2
    omega
  have hcap : Cap (ext G path3 (portRel P)) (a + 1) := (cap_two_iff hC path3_cap P).2 (by
    intro M hM hMa x y hxy hn
    rcases path3_pair x y hxy hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmain M hM hMa
    · rw [union_comm]; exact hmain M hM hMa)
  refine ⟨⟨n, 3, G, G, path3, P, hn, ⟨le_rfl, hG, hC, path3_tf, ?_, ?_, oldTraces_iff_cap.2 hcap, ?_⟩, le_rfl⟩⟩
  · intro w
    fin_cases w
    · intro x hx y hy hxy
      exact hG v x y (mem_filter.1 hx).2 hxy (mem_filter.1 hy).2
    · exact indep_empty
    · intro x hx y hy
      rw [mem_singleton.1 hx, mem_singleton.1 hy]
      exact SimpleGraph.irrefl _
  · intro x y hxy
    rcases path3_mid x y hxy with rfl | rfl
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
  · rintro I J - ⟨u, -, u', -, h, h'⟩
    exact absurd h h'

/-! ## Frontier obligations -/

/-- `G_EVENTUAL_RAMSEY_FRONTIER`, polarity PROVE. -/
def G_EVENTUAL_RAMSEY_FRONTIER : Prop :=
  ∀ m : ℕ, ∀ᶠ k in atTop, Nonempty (LowerWitness k m)

/-- `G_EVENTUAL_SMALL_TRANSVERSAL`, polarity PROVE. Sufficient only; necessity is not claimed. -/
def G_EVENTUAL_SMALL_TRANSVERSAL : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ L : UpperWitness k, (L.T.card : ℝ) ≤ ε * k

/-- `G_JOINT_SMALL_PORTS`, polarity PROVE: one certificate family for both parts. -/
def G_JOINT_SMALL_PORTS : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ L : LowerWitness k m, ∃ w z : Fin L.g,
    w ≠ z ∧ ¬ L.H.Adj w z ∧ ((L.P w ∪ L.P z).card : ℝ) ≤ ε * k

/-- `G_LINEAR_GAIN_INFINITELY_OFTEN`, polarity REFUTE (for part ii). -/
def G_LINEAR_GAIN_INFINITELY_OFTEN : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ k : ℕ in atTop, ∃ m : ℕ, ε * k ≤ m ∧ Nonempty (LowerWitness k m)

/-- The open obligations for `ErdosTarget`. Not inhabited in this file. -/
structure OpenFrontier : Prop where
  lower : G_EVENTUAL_RAMSEY_FRONTIER
  upper : G_EVENTUAL_SMALL_TRANSVERSAL

/-! ## Eventual bridges -/

theorem partI_iff : ErdosPartI ↔
    ∀ m : ℕ, ∀ᶠ k in atTop, classicalRamsey 3 k + m ≤ classicalRamsey 3 (k + 1) := by
  constructor
  · intro h m
    filter_upwards [tendsto_atTop.1 h (m : ℝ)] with k hk
    have : (classicalRamsey 3 k : ℝ) + m ≤ classicalRamsey 3 (k + 1) := by linarith
    exact_mod_cast this
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge b
    filter_upwards [h m] with k hk
    have : (classicalRamsey 3 k : ℝ) + m ≤ classicalRamsey 3 (k + 1) := by exact_mod_cast hk
    linarith

theorem partII_iff : ErdosPartII ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    (classicalRamsey 3 (k + 1) : ℝ) ≤ classicalRamsey 3 k + ε * k := by
  unfold ErdosPartII
  rw [isLittleO_iff]
  refine forall_congr' fun ε => forall_congr' fun hε => ?_
  refine eventually_congr ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  have h1 : (classicalRamsey 3 (a + 1) : ℝ) ≤ classicalRamsey 3 (a + 1 + 1) := by
    exact_mod_cast ramsey_mono a
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  constructor <;> intro h <;> linarith

theorem partI_of_frontier (h : G_EVENTUAL_RAMSEY_FRONTIER) : ErdosPartI :=
  partI_iff.2 fun m => by
    filter_upwards [h m, eventually_ge_atTop 1] with k ⟨L⟩ hk
    exact L.gap hk

theorem partII_of_frontier (h : G_EVENTUAL_SMALL_TRANSVERSAL) : ErdosPartII :=
  partII_iff.2 fun ε hε => by
    filter_upwards [h ε hε, eventually_ge_atTop 1] with k ⟨L, hL⟩ hk
    have : (classicalRamsey 3 (k + 1) : ℝ) ≤ classicalRamsey 3 k + L.T.card := by
      exact_mod_cast L.gap hk
    linarith

/-- **Conditional recovery** of both source targets. The hypothesis is open. -/
theorem full_settlement_from_frontier (F : OpenFrontier) : ErdosTarget :=
  ⟨partI_of_frontier F.lower, partII_of_frontier F.upper⟩

/-- **One family suffices.** Unbounded gains whose ports contain a non-adjacent pair of total size
`o(k)` give both frontier fields. -/
theorem openFrontier_of_joint (h : G_JOINT_SMALL_PORTS) : OpenFrontier where
  lower := fun m => by
    filter_upwards [h m 1 one_pos] with k ⟨L, _⟩
    exact ⟨L⟩
  upper := fun ε hε => by
    have h1 := (tendsto_add_atTop_nat 1).eventually (h 0 (ε / 2) (by linarith))
    filter_upwards [h1, eventually_ge_atTop 1] with k hk hk1
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    obtain ⟨L, w, z, hne, hwz, hc⟩ := hk
    refine ⟨L.toUpper hne hwz, hc.trans ?_⟩
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    push_cast
    nlinarith

theorem not_partII_of_linear_gain (h : G_LINEAR_GAIN_INFINITELY_OFTEN) : ¬ ErdosPartII := by
  intro hII
  obtain ⟨ε, hε, hf⟩ := h
  obtain ⟨k, ⟨m, hm, ⟨L⟩⟩, h2, hk⟩ := (hf.and_eventually
    ((partII_iff.1 hII (ε / 2) (by linarith)).and (eventually_ge_atTop 1))).exists
  have h3 : (classicalRamsey 3 k : ℝ) + m ≤ classicalRamsey 3 (k + 1) := by
    exact_mod_cast L.gap hk
  have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

/-! ## Unconditional obstruction: ports must grow -/

/-- Gaps are not eventually bounded: for every `r`, infinitely many `b` have gap above `r`. -/
theorem frequently_large_gap (r : ℕ) : ∃ᶠ b in atTop,
    classicalRamsey 3 (b + 1) + r < classicalRamsey 3 (b + 2) := by
  intro hev
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  have hstep : ∀ j, classicalRamsey 3 (K + j + 1) ≤ classicalRamsey 3 (K + 1) + r * j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := not_lt.1 (hK (K + j) (by omega))
      rw [Nat.mul_succ]
      rw [show K + (j + 1) + 1 = K + j + 2 by omega]
      omega
  obtain ⟨M, hM⟩ := Frac.ramsey_superlinear (r + classicalRamsey 3 (K + 1) + 1)
  have h1 := hM (K + M) (by omega)
  have h2 := hstep M
  nlinarith [Nat.zero_le (r * K), Nat.zero_le (classicalRamsey 3 (K + 1) * (K + M)),
    Nat.zero_le (r * classicalRamsey 3 (K + 1)), Nat.zero_le (r * r), Nat.zero_le (r * M),
    Nat.zero_le (classicalRamsey 3 (K + 1) * classicalRamsey 3 (K + 1)),
    Nat.zero_le (r * (r + classicalRamsey 3 (K + 1) + 1))]

/-- **Bounded ports fail infinitely often.** For every `r` there are infinitely many `k` such that
every lower witness at `k`, for any gain, any deletion and any host, has more than `r` vertices in
the union of the ports of *every* non-adjacent gadget pair. -/
theorem frequently_ports_large (r : ℕ) : ∃ᶠ k in atTop, ∀ (m : ℕ) (L : LowerWitness k m)
    (w z : Fin L.g), w ≠ z → ¬ L.H.Adj w z → r < (L.P w ∪ L.P z).card := by
  refine ((tendsto_add_atTop_nat 2).frequently (frequently_large_gap r |>.mono ?_))
  intro b hb m L w z hne hwz
  have := L.prev_gap hne hwz
  omega

/-- **No bounded-port family is a frontier**, already for the constant gain `m = 3`. Deletions,
port loads and deletion covers are unrestricted. -/
theorem no_bounded_port_family (r m : ℕ) (hm : 3 ≤ m) :
    ¬ ∀ᶠ k in atTop, ∃ L : LowerWitness k m, ∀ w, (L.P w).card ≤ r := by
  intro h
  obtain ⟨k, hk, L, hL⟩ := ((frequently_ports_large (r + r)).and_eventually h).exists
  obtain ⟨w, z, hne, hwz⟩ := exists_nonadj L.valid.gadget_tf
    (by simpa using hm.trans L.gain)
  have h1 := hk m L w z hne hwz
  have h2 := card_union_le (L.P w) (L.P z)
  have h3 := hL w
  have h4 := hL z
  omega

/-- **Part i forces all ports to grow**, for every allowance-one surgery on every critical host. -/
theorem partI_forces_large_ports (h : ErdosPartI) (r : ℕ) : ∀ᶠ k in atTop,
    ∀ (m : ℕ) (L : LowerWitness k m) (w z : Fin L.g), w ≠ z → ¬ L.H.Adj w z →
      r < (L.P w ∪ L.P z).card := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (partI_iff.1 h (r + 1))
  filter_upwards [eventually_ge_atTop (K + 2)] with k hk m L w z hne hwz
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
  have h1 := L.prev_gap hne hwz
  have h3 := hK (b + 1) (by omega)
  change _ ≤ classicalRamsey 3 (b + 2) at h3
  omega

end Erdos544.Frontier

#print axioms Erdos544.Frontier.full_settlement_from_frontier
#print axioms Erdos544.Frontier.openFrontier_of_joint
#print axioms Erdos544.Frontier.not_partII_of_linear_gain
#print axioms Erdos544.Frontier.lowerWitness_three
#print axioms Erdos544.Frontier.partI_iff
#print axioms Erdos544.Frontier.partII_iff
#print axioms Erdos544.Frontier.ValidSurgery.pair_conflict
#print axioms Erdos544.Frontier.LowerWitness.prev_gap
#print axioms Erdos544.Frontier.ValidSurgery.port_telescope
#print axioms Erdos544.Frontier.ValidSurgery.pooled_gain_lt
#print axioms Erdos544.Frontier.cover_reduction
#print axioms Erdos544.Frontier.shielded_star_reduction
#print axioms Erdos544.Frontier.frequently_ports_large
#print axioms Erdos544.Frontier.no_bounded_port_family
#print axioms Erdos544.Frontier.partI_forces_large_ports
