import Erdos544.RamseyMaximalCover

/-!
# Edge surgery: delete host edges, then attach a gadget

`G` is the host, `F ≤ G` a retained spanning subgraph, `H` a gadget attached through ports
`P w : Finset V`. Ports only have to be independent in `F`, not in `G`.
Second half: `F = cut G D` for a symmetric relation `D`; exact mixed-triangle compatibility
(`cut_tf_iff`), traces (`indep_iff_trace`), restoration (`safe_restoration`, `exists_surgery_iff`)
and the exact deleted-edge residual certificate (`newTrace_iff`, `cut_cap_iff`, `cut_transfer`).
No statement assumes that deleting edges keeps the independence cap: `F` never gets a `Cap F a`.
`classicalRamsey` is the textual copy in `Erdos544.RamseyExtensionProfile`.
-/

namespace Erdos544.Surgery

open Finset SimpleGraph Erdos544.Ext Erdos544.Deficit Erdos544.Cover

variable {V W : Type*}

/-! ## Deleted-edge witnesses -/

/-- `I` contains both ends of an edge of `G` that is missing in `F`. -/
def DeletedWitness (G F : SimpleGraph V) (I : Finset V) : Prop :=
  ∃ u ∈ I, ∃ v ∈ I, G.Adj u v ∧ ¬ F.Adj u v

theorem indep_anti {G F : SimpleGraph V} (hFG : F ≤ G) {I : Finset V} (hI : Indep G I) :
    Indep F I := fun u hu v hv h => hI u hu v hv (hFG h)

/-- **Classification.** The new independent sets are those with a deleted-edge witness. -/
theorem deletedWitness_iff {G F : SimpleGraph V} {I : Finset V} (hI : Indep F I) :
    DeletedWitness G F I ↔ ¬ Indep G I := by
  constructor
  · rintro ⟨u, hu, v, hv, h, -⟩ hG
    exact hG u hu v hv h
  · intro h
    simp only [Indep, not_forall, not_not] at h
    obtain ⟨u, hu, v, hv, h⟩ := h
    exact ⟨u, hu, v, hv, h, hI u hu v hv⟩

/-! ## Exact two-class transfer -/

section transfer
variable [DecidableEq V]

/-- Obligation for traces that were already independent in the host. -/
def OldTraces (G : SimpleGraph V) (H : SimpleGraph W) (P : W → Finset V) (N : ℕ) : Prop :=
  ∀ (I : Finset V) (J : Finset W), Indep G I → Indep H J → Disjoint I (U P J) →
    I.card + J.card ≤ N

/-- Obligation for traces created by the deletion. -/
def NewTraces (G F : SimpleGraph V) (H : SimpleGraph W) (P : W → Finset V) (N : ℕ) : Prop :=
  ∀ (I : Finset V) (J : Finset W), Indep F I → DeletedWitness G F I → Indep H J →
    Disjoint I (U P J) → I.card + J.card ≤ N

/-- **Exact two-class theorem.** No cap on `G` or `F`, no condition on the ports. -/
theorem two_class_iff {G F : SimpleGraph V} (hFG : F ≤ G) (H : SimpleGraph W)
    (P : W → Finset V) (N : ℕ) :
    Cap (ext F H (portRel P)) N ↔ OldTraces G H P N ∧ NewTraces G F H P N := by
  rw [cap_iff_deletion]
  constructor
  · exact fun h => ⟨fun I J hI hJ hd => h J hJ I (indep_anti hFG hI) hd,
      fun I J hI _ hJ hd => h J hJ I hI hd⟩
  · rintro ⟨h1, h2⟩ J hJ I hI hd
    by_cases hG : Indep G I
    · exact h1 I J hG hJ hd
    · exact h2 I J hI ((deletedWitness_iff hI).2 hG) hJ hd

/-- The old-trace obligation is the ordinary cap of the join over `G`. -/
theorem oldTraces_iff_cap {G : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} {N : ℕ} :
    OldTraces G H P N ↔ Cap (ext G H (portRel P)) N := by
  rw [cap_iff_deletion]
  exact ⟨fun h J hJ I hI hd => h I J hI hJ hd, fun h I J hI hJ hd => h J hJ I hI hd⟩

/-- The old-trace obligation in deficit form; here `Cap G a` is the cap of the *host*. -/
theorem oldTraces_iff_deficit [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {P : W → Finset V} {a s : ℕ} (hG : Cap G a) :
    OldTraces G H P (a + s) ↔ ∀ p, Realizable G (portRel P) a p → Good H s p :=
  oldTraces_iff_cap.trans (cap_iff_realizable hG)

/-! ## Repairs -/

/-- **Repair loss.** Any repair set `B` bounds the excess; no minimum cover is involved. -/
theorem repair_loss {G : SimpleGraph V} {a : ℕ} (hG : Cap G a) {I B : Finset V} (hB : B ⊆ I)
    (hI : Indep G (I \ B)) : I.card ≤ a + B.card := by
  have h1 := hG _ hI
  have h2 := card_sdiff_add_card_eq_card hB
  omega

/-- A set of vertices of `I` covering the deleted edges inside `I` is a repair set. -/
theorem repair_of_cover {G F : SimpleGraph V} {I B : Finset V} (hI : Indep F I)
    (hc : ∀ u ∈ I, ∀ v ∈ I, G.Adj u v → ¬ F.Adj u v → u ∈ B ∨ v ∈ B) : Indep G (I \ B) := by
  intro u hu v hv h
  rw [mem_sdiff] at hu hv
  rcases hc u hu.1 v hv.1 h (hI u hu.1 v hv.1) with h' | h'
  · exact hu.2 h'
  · exact hv.2 h'

/-- **Repair-aware form**, exact: the deficit of the repaired trace stays available. -/
theorem newTraces_iff_repair {G F : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} {N : ℕ} :
    NewTraces G F H P N ↔ ∀ (I : Finset V) (J : Finset W), Indep F I → DeletedWitness G F I →
      Indep H J → Disjoint I (U P J) →
      ∃ B ⊆ I, Indep G (I \ B) ∧ (I \ B).card + B.card + J.card ≤ N := by
  constructor
  · intro h I J hI hw hJ hd
    exact ⟨I, Subset.rfl, by simp [Indep], by simpa using h I J hI hw hJ hd⟩
  · intro h I J hI hw hJ hd
    obtain ⟨B, hB, -, h1⟩ := h I J hI hw hJ hd
    rwa [card_sdiff_add_card_eq_card hB] at h1

/-- **Shielding with a local repair budget** (sufficient, not necessary). -/
theorem repair_shield {G F : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} {a s : ℕ}
    (hFG : F ≤ G) (hG : Cap G a) (hold : OldTraces G H P (a + s))
    (b : Finset V → Finset W → ℕ)
    (hb : ∀ I J, Indep F I → DeletedWitness G F I → Indep H J → Disjoint I (U P J) →
      b I J + J.card ≤ s ∧ ∃ B ⊆ I, Indep G (I \ B) ∧ B.card ≤ b I J) :
    Cap (ext F H (portRel P)) (a + s) := by
  refine (two_class_iff hFG H P _).2 ⟨hold, fun I J hI hw hJ hd => ?_⟩
  obtain ⟨h1, B, hB, h2, h3⟩ := hb I J hI hw hJ hd
  have := repair_loss hG hB h2
  omega

end transfer

/-! ## Deleted stars -/

/-- `F` is `G` minus the edges from `c` to `D`, and `D` is exactly the set of deleted leaves. -/
structure StarDeletion (G F : SimpleGraph V) (c : V) (D : Finset V) : Prop where
  le : F ≤ G
  center : ∀ u v, G.Adj u v → ¬ F.Adj u v → u = c ∨ v = c
  leaf : ∀ v, v ∈ D ↔ G.Adj c v ∧ ¬ F.Adj c v

/-- Delete the edges from `c` to `D`. -/
def delStar (G : SimpleGraph V) (c : V) (D : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ (u = c ∧ v ∈ D) ∧ ¬ (v = c ∧ u ∈ D)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => SimpleGraph.irrefl _ h.1⟩

/-- Every set of neighbours of `c` can be deleted. -/
theorem delStar_spec {G : SimpleGraph V} {c : V} {D : Finset V} (hD : ∀ d ∈ D, G.Adj c d) :
    StarDeletion G (delStar G c D) c D where
  le := fun _ _ h => h.1
  center := by
    intro u v h h'
    by_contra hne
    push Not at hne
    exact h' ⟨h, fun h => hne.1 h.1, fun h => hne.2 h.1⟩
  leaf := by
    intro v
    constructor
    · exact fun hv => ⟨hD v hv, fun h => h.2.1 ⟨rfl, hv⟩⟩
    · rintro ⟨h, h'⟩
      by_contra hv
      exact h' ⟨h, fun h => hv h.2, fun hh => h.ne hh.1.symm⟩

section star
variable {G F : SimpleGraph V} {c : V} {D : Finset V}

/-- New independent sets are those containing the centre and a deleted leaf. -/
theorem StarDeletion.witness_iff (h : StarDeletion G F c D) {I : Finset V} :
    DeletedWitness G F I ↔ c ∈ I ∧ ∃ d ∈ D, d ∈ I := by
  constructor
  · rintro ⟨u, hu, v, hv, h1, h2⟩
    rcases h.center u v h1 h2 with rfl | rfl
    · exact ⟨hu, v, (h.leaf v).2 ⟨h1, h2⟩, hv⟩
    · exact ⟨hv, u, (h.leaf u).2 ⟨h1.symm, fun h => h2 h.symm⟩, hu⟩
  · rintro ⟨hc, d, hd, hI⟩
    exact ⟨c, hc, d, hI, (h.leaf d).1 hd⟩

variable [DecidableEq V]

/-- **One-vertex repair.** Removing the centre restores independence in `G`. -/
theorem StarDeletion.erase_indep (h : StarDeletion G F c D) {I : Finset V} (hI : Indep F I) :
    Indep G (I.erase c) := by
  intro u hu v hv huv
  rw [mem_erase] at hu hv
  rcases h.center u v huv (hI u hu.2 v hv.2) with h' | h'
  · exact hu.1 h'
  · exact hv.1 h'

omit [DecidableEq V] in
/-- Deleting a star raises the independence cap by at most one. -/
theorem StarDeletion.cap_succ (h : StarDeletion G F c D) {a : ℕ} (hG : Cap G a) :
    Cap F (a + 1) := by
  classical
  intro I hI
  have h1 := hG _ (h.erase_indep hI)
  have h2 := pred_card_le_card_erase (s := I) (a := c)
  omega

/-- Putting the centre back. -/
theorem StarDeletion.insert_indep (h : StarDeletion G F c D) {X : Finset V} (hX : Indep G X)
    (hc : ∀ x ∈ X, ¬ F.Adj c x) : Indep F (insert c X) := by
  intro u hu v hv huv
  rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hv with hv' | hv'
  · exact huv.ne (hu'.trans hv'.symm)
  · exact hc v hv' (hu' ▸ huv)
  · exact hc u hu' (hv' ▸ huv.symm)
  · exact hX u hu' v hv' (h.le huv)

/-- The residual obligation of a deleted star. `X` is a new trace without its centre. -/
def Residual (G F : SimpleGraph V) (H : SimpleGraph W) (P : W → Finset V) (c : V) (D : Finset V)
    (a : ℕ) : Prop :=
  ∀ (X : Finset V) (J : Finset W), Indep G X → c ∉ X → (∀ x ∈ X, ¬ F.Adj c x) →
    (∃ d ∈ D, d ∈ X) → Indep H J → c ∉ U P J → Disjoint X (U P J) → X.card + J.card ≤ a

/-- **Exact star residual.** The centre pays the extra unit; `X` keeps its whole deficit. -/
theorem StarDeletion.residual_iff (h : StarDeletion G F c D) (H : SimpleGraph W)
    (P : W → Finset V) (a : ℕ) : NewTraces G F H P (a + 1) ↔ Residual G F H P c D a := by
  constructor
  · rintro hn X J hX hc hF ⟨d, hd, hdX⟩ hJ hcU hdis
    have := hn (insert c X) J (h.insert_indep hX hF)
      (h.witness_iff.2 ⟨mem_insert_self _ _, d, hd, mem_insert_of_mem hdX⟩) hJ
      (disjoint_insert_left.2 ⟨hcU, hdis⟩)
    rw [card_insert_of_notMem hc] at this
    omega
  · intro hr I J hI hw hJ hdis
    obtain ⟨hc, d, hd, hdI⟩ := h.witness_iff.1 hw
    have := hr (I.erase c) J (h.erase_indep hI) (notMem_erase _ _)
      (fun x hx => hI c hc x (mem_of_mem_erase hx))
      ⟨d, hd, mem_erase.2 ⟨(((h.leaf d).1 hd).1.ne).symm, hdI⟩⟩ hJ
      (Finset.disjoint_left.1 hdis hc) (hdis.mono_left (erase_subset _ _))
    have h2 := card_erase_add_one hc
    omega

/-- **Exact criterion for a deleted star with allowance one.** -/
theorem StarDeletion.cap_iff (h : StarDeletion G F c D) (H : SimpleGraph W) (P : W → Finset V)
    (a : ℕ) : Cap (ext F H (portRel P)) (a + 1) ↔
      OldTraces G H P (a + 1) ∧ Residual G F H P c D a := by
  rw [two_class_iff h.le, h.residual_iff]

/-- Edgeless gadget: one inequality per residual trace. -/
theorem residual_edgeless_iff [Fintype W] (P : W → Finset V) (a : ℕ) :
    Residual G F (⊥ : SimpleGraph W) P c D a ↔
      ∀ X : Finset V, Indep G X → c ∉ X → (∀ x ∈ X, ¬ F.Adj c x) → (∃ d ∈ D, d ∈ X) →
        X.card + (univ.filter fun w => c ∉ P w ∧ Disjoint X (P w)).card ≤ a := by
  constructor
  · intro h X h1 h2 h3 h4
    refine h X _ h1 h2 h3 h4 (fun _ _ _ _ h => h) ?_ ?_
    · simp only [U, mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and]
      exact fun w hw => hw.1
    · rw [U, disjoint_biUnion_right]
      exact fun w hw => (mem_filter.1 hw).2.2
  · intro h X J h1 h2 h3 h4 _ hc hd
    have h5 := h X h1 h2 h3 h4
    have h6 : J ⊆ univ.filter fun w => c ∉ P w ∧ Disjoint X (P w) := fun w hw => by
      refine mem_filter.2 ⟨mem_univ _, fun hcw => hc (mem_biUnion.2 ⟨w, hw, hcw⟩), ?_⟩
      exact (disjoint_biUnion_right _ _ _).1 hd w hw
    have := card_le_card h6
    omega

/-- **Shielding, allowance one.** Every port contains the centre or all deleted leaves. -/
theorem StarDeletion.shield_one (h : StarDeletion G F c D) {H : SimpleGraph W}
    {P : W → Finset V} {a : ℕ} (hG : Cap G a) (hold : OldTraces G H P (a + 1))
    (hs : ∀ w, c ∈ P w ∨ D ⊆ P w) : Cap (ext F H (portRel P)) (a + 1) := by
  refine (h.cap_iff H P a).2 ⟨hold, ?_⟩
  rintro X J hX - - ⟨d, hd, hdX⟩ - hc hdis
  have hJ : J = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    rcases hs w with h1 | h1
    · exact hc (mem_biUnion.2 ⟨w, hw, h1⟩)
    · exact Finset.disjoint_left.1 hdis hdX (mem_biUnion.2 ⟨w, hw, h1 hd⟩)
  rw [hJ, card_empty]
  exact hG X hX

end star

/-! ## Ramsey transfer and the bounded-gap obstruction -/

section ramsey
variable [Fintype V] [Fintype W] [DecidableEq V]
variable {G F : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} {a : ℕ}

omit [Fintype V] [Fintype W] [DecidableEq V] in
theorem tf_anti (hFG : F ≤ G) (hG : TF G) : TF F :=
  fun u v w h1 h2 h3 => hG u v w (hFG h1) (hFG h2) (hFG h3)

/-- **Surgery transfer.** Ports are independent in `F` only. -/
theorem surgery_transfer {s : ℕ} (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hG : TF G) (hFG : F ≤ G) (hH : TF H) (hP : ∀ w, Indep F (P w))
    (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y))
    (hold : OldTraces G H P (a + s)) (hnew : NewTraces G F H P (a + s)) :
    classicalRamsey 3 (a + 1) + Fintype.card W ≤ classicalRamsey 3 (a + s + 1) :=
  threshold_increment hn (port_tf (tf_anti hFG hG) hH hP hd)
    ((two_class_iff hFG H P _).2 ⟨hold, hnew⟩)

/-- **Deleted-star transfer**, `R(3,k+1) ≥ R(3,k) + |W|`. -/
theorem star_transfer {k : ℕ} (hk : 1 ≤ k) {c : V} {D : Finset V}
    (hn : Fintype.card V + 1 = classicalRamsey 3 k) (hG : TF G) (h : StarDeletion G F c D)
    (hH : TF H) (hP : ∀ w, Indep F (P w)) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y))
    (hold : OldTraces G H P k) (hres : Residual G F H P c D (k - 1)) :
    classicalRamsey 3 k + Fintype.card W ≤ classicalRamsey 3 (k + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  exact surgery_transfer (s := 1) hn hG h.le hH hP hd hold ((h.residual_iff H P a).2 hres)

/-- **Bounded-gap obstruction.** If the gap after `a + 1` is below `m`, then in *every* critical
`G`, for *every* deleted star, *every* triangle-free `H` with at least `m` vertices and *every*
`F`-independent port system disjoint along edges of `H`, there is an old or a residual
obstruction. -/
theorem star_gap_obstruction {m : ℕ}
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hG : TF G) (hC : Cap G a)
    {c : V} {D : Finset V} (h : StarDeletion G F c D) (hm : m ≤ Fintype.card W) (hH : TF H)
    (hP : ∀ w, Indep F (P w)) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y)) :
    (∃ (I : Finset V) (J : Finset W), Indep G I ∧ Indep H J ∧ Disjoint I (U P J) ∧
      2 ≤ J.card ∧ a + 2 ≤ I.card + J.card) ∨
    (∃ (X : Finset V) (J : Finset W), Indep G X ∧ c ∉ X ∧ (∀ x ∈ X, ¬ F.Adj c x) ∧
      (∃ d ∈ D, d ∈ X) ∧ Indep H J ∧ J.Nonempty ∧ (∀ w ∈ J, c ∉ P w) ∧ Disjoint X (U P J) ∧
      a + 1 ≤ X.card + J.card) := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have := surgery_transfer (s := 1) hn hG h.le hH hP hd (by
    intro I J hI hJ hdis
    have h3 := hC I hI
    by_contra hlt
    have := h1 I J hI hJ hdis (by omega)
    omega) ((h.residual_iff H P a).2 (by
    intro X J hX hc hF hD hJ hcU hdis
    have h3 := hC X hX
    by_contra hlt
    obtain ⟨d, hd, hdX⟩ := hD
    have := h2 X J hX hc hF ⟨d, hd, hdX⟩ hJ (card_pos.1 (by omega))
      (fun w hw hcw => hcU (mem_biUnion.2 ⟨w, hw, hcw⟩)) hdis
    omega))
  rw [show a + 1 + 1 = a + 2 from rfl] at this
  omega

/-- With the old-trace condition supplied, only the residual obstruction is left. -/
theorem star_gap_residual {m : ℕ}
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hG : TF G) (hC : Cap G a)
    {c : V} {D : Finset V} (h : StarDeletion G F c D) (hm : m ≤ Fintype.card W) (hH : TF H)
    (hP : ∀ w, Indep F (P w)) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y))
    (hold : OldTraces G H P (a + 1)) :
    ∃ (X : Finset V) (J : Finset W), Indep G X ∧ c ∉ X ∧ (∀ x ∈ X, ¬ F.Adj c x) ∧
      (∃ d ∈ D, d ∈ X) ∧ Indep H J ∧ J.Nonempty ∧ (∀ w ∈ J, c ∉ P w) ∧ Disjoint X (U P J) ∧
      a + 1 ≤ X.card + J.card := by
  rcases star_gap_obstruction hgap hn hG hC h hm hH hP hd with ⟨I, J, h1, h2, h3, -, h4⟩ | h'
  · have := hold I J h1 h2 h3
    omega
  · exact h'

/-- **Obstructions avoid any prescribed vertex.** If the gap is below `m`, then for every critical
`G`, every vertex `c` and every `m` independent sets `Q w`, some independent `I` not containing `c`
misses all `Q w`, `w ∈ J`, with `|J| ≥ 2` and `|I| + |J| ≥ a + 2`. Proof: isolate `c` and add it to
all ports. -/
theorem obstruction_avoids {m : ℕ}
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hG : TF G) (hC : Cap G a)
    (c : V) (Q : Fin m → Finset V) (hQ : ∀ w, Indep G (Q w)) :
    ∃ (I : Finset V) (J : Finset (Fin m)), Indep G I ∧ c ∉ I ∧ (∀ w ∈ J, Disjoint I (Q w)) ∧
      2 ≤ J.card ∧ a + 2 ≤ I.card + J.card := by
  classical
  have h := delStar_spec (G := G) (c := c) (D := univ.filter fun v => G.Adj c v) (by simp)
  have hc : ∀ v, ¬ (delStar G c (univ.filter fun v => G.Adj c v)).Adj c v := by
    rintro v ⟨h1, h2, -⟩
    exact h2 ⟨rfl, by simpa using h1⟩
  rcases star_gap_obstruction (H := (⊥ : SimpleGraph (Fin m))) (P := fun w => insert c (Q w))
    hgap hn hG hC h (by simp) (fun _ _ _ h => h.elim)
    (fun w => h.insert_indep (hQ w) fun x _ => hc x) (fun _ _ h => h.elim) with
    ⟨I, J, h1, -, h3, h4, h5⟩ | ⟨X, J, -, -, -, -, -, ⟨w, hw⟩, h6, -⟩
  · have h7 : ∀ w ∈ J, Disjoint I (insert c (Q w)) := (disjoint_biUnion_right _ _ _).1 h3
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < J.card by omega)
    exact ⟨I, J, h1, (disjoint_insert_right.1 (h7 w hw)).1,
      fun w hw => (disjoint_insert_right.1 (h7 w hw)).2, h4, h5⟩
  · exact absurd (mem_insert_self _ _) (h6 w hw)

end ramsey

/-! ## Deleted-edge relations and the cut host -/

section relation

/-- `G` with the pairs in `D` deleted. `D` need not be irreflexive or contained in `G`. -/
def cut (G : SimpleGraph V) (D : V → V → Prop) (hD : ∀ x y, D x y → D y x) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ D x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (hD _ _ h')⟩⟩
  loopless := ⟨fun _ h => SimpleGraph.irrefl _ h.1⟩

@[simp] theorem cut_adj {G : SimpleGraph V} {D : V → V → Prop} {hD : ∀ x y, D x y → D y x}
    {x y : V} : (cut G D hD).Adj x y ↔ G.Adj x y ∧ ¬ D x y := Iff.rfl

theorem cut_le {G : SimpleGraph V} {D : V → V → Prop} (hD : ∀ x y, D x y → D y x) :
    cut G D hD ≤ G := fun _ _ h => h.1

/-- When `D ⊆ G`, the relation `D` is exactly the set of missing edges. -/
theorem deleted_iff {G : SimpleGraph V} {D : V → V → Prop} {hD : ∀ x y, D x y → D y x}
    (hDG : ∀ x y, D x y → G.Adj x y) {x y : V} :
    G.Adj x y ∧ ¬ (cut G D hD).Adj x y ↔ D x y := by
  rw [cut_adj]
  exact ⟨fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩, fun h => ⟨hDG _ _ h, fun h' => h'.2 h⟩⟩

/-- Every spanning subgraph is a cut host, by a symmetric relation contained in `G`. -/
theorem eq_cut_of_le {G F : SimpleGraph V} (hFG : F ≤ G) :
    F = cut G (fun x y => G.Adj x y ∧ ¬ F.Adj x y)
      (fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩) := by
  ext x y
  rw [cut_adj]
  exact ⟨fun h => ⟨hFG h, fun h' => h'.2 h⟩, fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩⟩

/-- Deleting more gives a smaller host. -/
theorem cut_anti {G : SimpleGraph V} {D₀ D₁ : V → V → Prop} (h₀ : ∀ x y, D₀ x y → D₀ y x)
    (h₁ : ∀ x y, D₁ x y → D₁ y x) (h : ∀ x y, D₀ x y → D₁ x y) : cut G D₁ h₁ ≤ cut G D₀ h₀ :=
  fun _ _ h' => ⟨h'.1, fun hd => h'.2 (h _ _ hd)⟩

/-- The canonical relation `D_P`: edges of `G` with both ends in a common port. -/
def canonical (G : SimpleGraph V) (P : W → Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ w, x ∈ P w ∧ y ∈ P w

theorem canonical_iff {G : SimpleGraph V} {P : W → Finset V} {x y : V} :
    canonical G P x y ↔ G.Adj x y ∧ ∃ w, x ∈ P w ∧ y ∈ P w := Iff.rfl

theorem canonical_symm (G : SimpleGraph V) (P : W → Finset V) (x y : V)
    (h : canonical G P x y) : canonical G P y x :=
  ⟨h.1.symm, h.2.imp fun _ h => ⟨h.2, h.1⟩⟩

/-! ## Mixed-triangle compatibility -/

/-- **Host-host-gadget triangles.** They are absent iff `D` contains the canonical relation. -/
theorem canonical_le_iff {G : SimpleGraph V} {D : V → V → Prop} (hD : ∀ x y, D x y → D y x)
    (P : W → Finset V) :
    (∀ x y, canonical G P x y → D x y) ↔ ∀ w, Indep (cut G D hD) (P w) :=
  ⟨fun h w x hx y hy h' => h'.2 (h x y ⟨h'.1, w, hx, hy⟩),
    fun h x y ⟨hG, w, hx, hy⟩ => by_contra fun h' => h w x hx y hy ⟨hG, h'⟩⟩

/-- **Mixed-triangle compatibility**, exact: the two obstructions are independent of each other. -/
theorem cut_tf_iff {G : SimpleGraph V} {H : SimpleGraph W} (hG : TF G) (hH : TF H)
    {D : V → V → Prop} (hD : ∀ x y, D x y → D y x) (P : W → Finset V) :
    TF (ext (cut G D hD) H (portRel P)) ↔
      (∀ x y, canonical G P x y → D x y) ∧ ∀ u v, H.Adj u v → Disjoint (P u) (P v) := by
  rw [ext_tf_iff, canonical_le_iff hD]
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun w u hu v hv => h1 w u v hu hv,
      fun u v h => Finset.disjoint_left.2 fun x hx hy => h2 x u v hx hy h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun u v w a b c => hG u v w a.1 b.1 c.1, hH, fun w u v hu hv => h1 w u hu v hv,
      fun x u v hx hy h => Finset.disjoint_left.1 (h2 u v h) hx hy⟩

end relation

/-! ## Traces and safe restoration -/

section traces
variable [DecidableEq V]

/-- The host part `I` of an independent set of the join with gadget part `J`. -/
def Trace (F : SimpleGraph V) (P : W → Finset V) (I : Finset V) (J : Finset W) : Prop :=
  Indep F I ∧ Disjoint I (U P J)

/-- **Exact independent-trace characterization.** -/
theorem indep_iff_trace (F : SimpleGraph V) (H : SimpleGraph W) (P : W → Finset V)
    (I : Finset V) (J : Finset W) :
    Indep (ext F H (portRel P)) (I.disjSum J) ↔ Indep H J ∧ Trace F P I J := by
  rw [indep_disjSum_iff, Trace, disjoint_U]
  tauto

/-- The same for an arbitrary vertex set of the join, with additive cardinality. -/
theorem trace_split (F : SimpleGraph V) (H : SimpleGraph W) (P : W → Finset V)
    (S : Finset (V ⊕ W)) :
    S = S.toLeft.disjSum S.toRight ∧ S.card = S.toLeft.card + S.toRight.card ∧
      (Indep (ext F H (portRel P)) S ↔ Indep H S.toRight ∧ Trace F P S.toLeft S.toRight) := by
  have h : S = S.toLeft.disjSum S.toRight := (Finset.toLeft_disjSum_toRight).symm
  refine ⟨h, ?_, ?_⟩
  · conv_lhs => rw [h, card_disjSum]
  · conv_lhs => rw [h]
    exact indep_iff_trace F H P _ _

omit [DecidableEq V] in
/-- Restoring host edges keeps the cap of the join. -/
theorem cap_restore {F₁ F₀ : SimpleGraph V} (h : F₁ ≤ F₀) {H : SimpleGraph W} {B : V → W → Prop}
    {N : ℕ} (hC : Cap (ext F₁ H B) N) : Cap (ext F₀ H B) N := by
  rw [cap_ext_iff] at hC ⊢
  exact fun I J hI => hC I J (indep_anti h hI)

/-- Restoring host edges keeps the new-trace certificate. -/
theorem newTraces_restore {G F₁ F₀ : SimpleGraph V} (h : F₁ ≤ F₀) {H : SimpleGraph W}
    {P : W → Finset V} {N : ℕ} (hN : NewTraces G F₁ H P N) : NewTraces G F₀ H P N := by
  intro I J hI hw hJ hd
  have hI' := indep_anti h hI
  exact hN I J hI' ((deletedWitness_iff hI').2 ((deletedWitness_iff hI).1 hw)) hJ hd

/-- **Safe-edge restoration.** Shrinking `D₁` to any `D₀` that still contains the canonical relation
keeps triangle-freeness, the cap, and the new-trace certificate. (The old one ignores `D`.) -/
theorem safe_restoration {G : SimpleGraph V} {H : SimpleGraph W} (hG : TF G) (hH : TF H)
    {P : W → Finset V} {D₀ D₁ : V → V → Prop} (h₀ : ∀ x y, D₀ x y → D₀ y x)
    (h₁ : ∀ x y, D₁ x y → D₁ y x) (hP : ∀ x y, canonical G P x y → D₀ x y)
    (h : ∀ x y, D₀ x y → D₁ x y) (N : ℕ) :
    cut G D₁ h₁ ≤ cut G D₀ h₀ ∧
    (TF (ext (cut G D₁ h₁) H (portRel P)) → TF (ext (cut G D₀ h₀) H (portRel P))) ∧
    (Cap (ext (cut G D₁ h₁) H (portRel P)) N → Cap (ext (cut G D₀ h₀) H (portRel P)) N) ∧
    (NewTraces G (cut G D₁ h₁) H P N → NewTraces G (cut G D₀ h₀) H P N) :=
  ⟨cut_anti h₀ h₁ h, fun hT => (cut_tf_iff hG hH h₀ P).2 ⟨hP, ((cut_tf_iff hG hH h₁ P).1 hT).2⟩,
    cap_restore (cut_anti h₀ h₁ h), newTraces_restore (cut_anti h₀ h₁ h)⟩

omit [DecidableEq V] in
/-- **Canonical normalization.** Some surgery with ports `P` works iff the canonical one does. -/
theorem exists_surgery_iff {G : SimpleGraph V} {H : SimpleGraph W} (hG : TF G) (hH : TF H)
    (P : W → Finset V) (N : ℕ) :
    (∃ F ≤ G, TF (ext F H (portRel P)) ∧ Cap (ext F H (portRel P)) N) ↔
      (∀ u v, H.Adj u v → Disjoint (P u) (P v)) ∧
        Cap (ext (cut G (canonical G P) (canonical_symm G P)) H (portRel P)) N := by
  constructor
  · rintro ⟨F, hF, hT, hC⟩
    rw [eq_cut_of_le hF] at hT hC
    obtain ⟨h1, h2⟩ := (cut_tf_iff hG hH _ P).1 hT
    exact ⟨h2, cap_restore (cut_anti _ _ h1) hC⟩
  · rintro ⟨h, hC⟩
    exact ⟨_, cut_le _, (cut_tf_iff hG hH _ P).2 ⟨fun _ _ h => h, h⟩, hC⟩

/-! ## Typed residuals of a deleted edge -/

/-- `x y` is a deleted edge of `G` avoiding all ports of `J`. -/
def Endpoint (G : SimpleGraph V) (D : V → V → Prop) (P : W → Finset V) (J : Finset W)
    (x y : V) : Prop := G.Adj x y ∧ D x y ∧ x ∉ U P J ∧ y ∉ U P J

/-- `z` avoids the ports of `J` and the closed `F`-neighbourhoods of `x` and `y`. -/
def ResidualVertex (F : SimpleGraph V) (P : W → Finset V) (J : Finset W) (x y z : V) : Prop :=
  z ∉ U P J ∧ z ≠ x ∧ z ≠ y ∧ ¬ F.Adj x z ∧ ¬ F.Adj y z

/-- `R` is `F`-independent and outside. (`Residual` is the older notion for deleted stars.) -/
def EdgeResidual (F : SimpleGraph V) (P : W → Finset V) (J : Finset W) (x y : V)
    (R : Finset V) : Prop := Indep F R ∧ ∀ z ∈ R, ResidualVertex F P J x y z

theorem indep_insert_iff {F : SimpleGraph V} {x : V} {R : Finset V} :
    Indep F (insert x R) ↔ Indep F R ∧ ∀ z ∈ R, ¬ F.Adj x z := by
  constructor
  · exact fun h => ⟨indep_subset h (subset_insert _ _),
      fun z hz => h x (mem_insert_self _ _) z (mem_insert_of_mem hz)⟩
  · rintro ⟨h1, h2⟩ u hu v hv huv
    rcases mem_insert.1 hu with hu' | hu' <;> rcases mem_insert.1 hv with hv' | hv'
    · exact huv.ne (hu'.trans hv'.symm)
    · exact h2 v hv' (hu' ▸ huv)
    · exact h2 u hu' (hv' ▸ huv.symm)
    · exact h1 u hu' v hv' huv

section residual
variable {G : SimpleGraph V} {D : V → V → Prop} {hD : ∀ x y, D x y → D y x}
  {H : SimpleGraph W} {P : W → Finset V} {J : Finset W}

/-- **Fixed-endpoint insertion**, both directions. -/
theorem edgeResidual_iff {x y : V} (he : Endpoint G D P J x y) {R : Finset V} :
    EdgeResidual (cut G D hD) P J x y R ↔
      Trace (cut G D hD) P (insert x (insert y R)) J ∧ x ∉ R ∧ y ∉ R := by
  obtain ⟨-, hd, hx, hy⟩ := he
  simp only [EdgeResidual, ResidualVertex, Trace, indep_insert_iff, disjoint_insert_left, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨⟨h1, fun z hz => (h2 z hz).2.2.2.2⟩, ?_⟩, hx, hy,
      Finset.disjoint_left.2 fun z hz => (h2 z hz).1⟩,
      fun h => (h2 x h).2.1 rfl, fun h => (h2 y h).2.2.1 rfl⟩
    rintro z (rfl | hz)
    · exact fun h => h.2 hd
    · exact (h2 z hz).2.2.2.1
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, -, -, h4⟩, h5, h6⟩
    exact ⟨h1, fun z hz => ⟨Finset.disjoint_left.1 h4 hz, fun h => h5 (h ▸ hz),
      fun h => h6 (h ▸ hz), h3 z (Or.inr hz), h2 z hz⟩⟩

/-- **Residual-witness decomposition**, exact: a trace is new iff it is a deleted edge `x y` missing
the ports of `J`, plus an independent set of the modified host outside both endpoints. -/
theorem newTrace_iff {I : Finset V} :
    Trace (cut G D hD) P I J ∧ ¬ Indep G I ↔
      ∃ x y R, Endpoint G D P J x y ∧ EdgeResidual (cut G D hD) P J x y R ∧
        I = insert x (insert y R) := by
  constructor
  · rintro ⟨⟨hI, hdis⟩, hn⟩
    obtain ⟨x, hx, y, hy, h1, h2⟩ := (deletedWitness_iff hI).2 hn
    have hd : D x y := by_contra fun h => h2 ⟨h1, h⟩
    have he : Endpoint G D P J x y :=
      ⟨h1, hd, Finset.disjoint_left.1 hdis hx, Finset.disjoint_left.1 hdis hy⟩
    have hIe : I = insert x (insert y ((I.erase x).erase y)) := by
      rw [insert_erase (mem_erase.2 ⟨h1.ne', hy⟩), insert_erase hx]
    refine ⟨x, y, (I.erase x).erase y, he, (edgeResidual_iff he).2 ⟨?_, by simp, by simp⟩, hIe⟩
    rw [← hIe]
    exact ⟨hI, hdis⟩
  · rintro ⟨x, y, R, he, hR, rfl⟩
    exact ⟨((edgeResidual_iff he).1 hR).1, fun h => h x (mem_insert_self _ _) y
      (mem_insert_of_mem (mem_insert_self _ _)) he.1⟩

/-- The two endpoints are not in the residual and are distinct. -/
theorem card_residual {x y : V} (he : Endpoint G D P J x y) {R : Finset V}
    (hR : EdgeResidual (cut G D hD) P J x y R) : (insert x (insert y R)).card = R.card + 2 := by
  obtain ⟨-, hx, hy⟩ := (edgeResidual_iff he).1 hR
  rw [card_insert_of_notMem (by simp [he.1.ne, hx]), card_insert_of_notMem hy]

variable (G D hD H P) in
/-- The residual certificate, one problem per deleted edge and gadget set. -/
def ResidualCert (N : ℕ) : Prop :=
  ∀ (J : Finset W) (x y : V) (R : Finset V), Indep H J → Endpoint G D P J x y →
    EdgeResidual (cut G D hD) P J x y R → R.card + 2 + J.card ≤ N

/-- **The new-trace certificate is the residual certificate.** -/
theorem newTraces_iff_residual {N : ℕ} :
    NewTraces G (cut G D hD) H P N ↔ ResidualCert G D hD H P N := by
  constructor
  · intro h J x y R hJ he hR
    obtain ⟨hT, hn⟩ := newTrace_iff.2 ⟨x, y, R, he, hR, rfl⟩
    have := h _ J hT.1 ((deletedWitness_iff hT.1).2 hn) hJ hT.2
    rwa [card_residual he hR] at this
  · intro h I J hI hw hJ hd
    obtain ⟨x, y, R, he, hR, rfl⟩ := newTrace_iff.1 ⟨⟨hI, hd⟩, (deletedWitness_iff hI).1 hw⟩
    rw [card_residual he hR]
    exact h J x y R hJ he hR

/-- **Exact cap criterion for edge surgery.** Take `N = a + s`. -/
theorem cut_cap_iff {N : ℕ} : Cap (ext (cut G D hD) H (portRel P)) N ↔
    OldTraces G H P N ∧ ResidualCert G D hD H P N := by
  rw [two_class_iff (cut_le hD), newTraces_iff_residual]

/-! ### Zero deletion -/

omit [DecidableEq V] in
theorem cut_false (G : SimpleGraph V) : cut G (fun _ _ => False) (fun _ _ h => h) = G := by
  ext x y; simp

theorem residualCert_false (N : ℕ) :
    ResidualCert G (fun _ _ => False) (fun _ _ h => h) H P N :=
  fun _ _ _ _ _ he => he.2.1.elim

/-- **Ordinary extension** is the case `D = ∅`: the ports must be `G`-independent, disjoint along
gadget edges, and only old traces are tested. -/
theorem zero_deletion (hG : TF G) (hH : TF H) (N : ℕ) :
    (TF (ext G H (portRel P)) ∧ Cap (ext G H (portRel P)) N) ↔
      (∀ w, Indep G (P w)) ∧ (∀ u v, H.Adj u v → Disjoint (P u) (P v)) ∧ OldTraces G H P N := by
  have h1 := cut_tf_iff hG hH (D := fun _ _ => False) (fun _ _ h => h) P
  have h2 := cut_cap_iff (G := G) (D := fun _ _ => False) (hD := fun _ _ h => h) (H := H)
    (P := P) (N := N)
  rw [canonical_le_iff (fun _ _ h => h)] at h1
  rw [cut_false] at h1 h2
  rw [h1, h2, and_assoc]
  simp only [residualCert_false, and_true]

/-! ### Repair-cover condition (sufficient only; new traces only) -/

/-- If each new trace `I` has a set `C ⊆ I` meeting its deleted edges, and every maximal independent
set `M` of `G` containing `I \ C` satisfies the coverage inequality with surcharge `|C|`, then the
new-trace certificate holds. -/
theorem repair_cover [Fintype V] {F : SimpleGraph V} {N : ℕ}
    (h : ∀ I J, Trace F P I J → ¬ Indep G I → Indep H J → ∃ C ⊆ I,
      (∀ x ∈ I, ∀ y ∈ I, G.Adj x y → ¬ F.Adj x y → x ∈ C ∨ y ∈ C) ∧
      ∀ M, MaxIndep G M → I \ C ⊆ M → M.card + J.card + C.card ≤ N + (M ∩ U P J).card) :
    NewTraces G F H P N := by
  intro I J hI hw hJ hd
  obtain ⟨C, hC, hc, hM⟩ := h I J ⟨hI, hd⟩ ((deletedWitness_iff hI).1 hw) hJ
  obtain ⟨M, hIM, hMax⟩ := exists_maxIndep (repair_of_cover hI hc)
  have h1 := hM M hMax hIM
  have h2 := card_sdiff_add_card_inter M (U P J)
  have h3 : I \ C ⊆ M \ U P J := fun z hz =>
    mem_sdiff.2 ⟨hIM hz, Finset.disjoint_left.1 hd (mem_sdiff.1 hz).1⟩
  have h4 := card_le_card h3
  have h5 := card_sdiff_add_card_eq_card hC
  omega

/-! ### Fully shielded deletions -/

/-- If every port meets every deleted edge, only `J = ∅` survives in the residual certificate. -/
theorem shielded_residual (hs : ∀ x y, G.Adj x y → D x y → ∀ w, x ∈ P w ∨ y ∈ P w) {N : ℕ} :
    ResidualCert G D hD H P N ↔
      ∀ I, Indep (cut G D hD) I → ¬ Indep G I → I.card ≤ N := by
  rw [← newTraces_iff_residual]
  constructor
  · intro h I hI hn
    simpa using h I ∅ hI ((deletedWitness_iff hI).2 hn) (by simp [Indep]) (by simp [U])
  · intro h I J hI hw hJ hd
    have hn := (deletedWitness_iff hI).1 hw
    obtain ⟨x, y, -, he, -, -⟩ := newTrace_iff.1 ⟨⟨hI, hd⟩, hn⟩
    have : J = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      rcases hs x y he.1 he.2.1 w with h' | h'
      · exact he.2.2.1 (mem_biUnion.2 ⟨w, hw, h'⟩)
      · exact he.2.2.2 (mem_biUnion.2 ⟨w, hw, h'⟩)
    simpa [this] using h I hI hn

omit [DecidableEq V] in
/-- **Shielding barrier.** If all ports meet one fixed pair `x, y`, the gadget is bipartite:
`x ∈ P u` is a proper 2-colouring. -/
theorem shielded_bipartite {x y : V} (hs : ∀ w, x ∈ P w ∨ y ∈ P w)
    (hd : ∀ u v, H.Adj u v → Disjoint (P u) (P v)) :
    ∀ u v, H.Adj u v → (x ∈ P u ↔ x ∉ P v) := by
  intro u v h
  have h1 := Finset.disjoint_left.1 (hd u v h)
  exact ⟨fun hu => h1 hu, fun hv => by_contra fun hu =>
    h1 ((hs u).resolve_left hu) ((hs v).resolve_left hv)⟩

omit [DecidableEq V] in
/-- A gadget vertex whose port contains both ends of a pair met by all ports is isolated. -/
theorem shielded_isolated {x y : V} (hs : ∀ w, x ∈ P w ∨ y ∈ P w)
    (hd : ∀ u v, H.Adj u v → Disjoint (P u) (P v)) {w : W} (hx : x ∈ P w) (hy : y ∈ P w) (v : W) :
    ¬ H.Adj w v := fun h =>
  (hs v).elim (Finset.disjoint_left.1 (hd w v h) hx) (Finset.disjoint_left.1 (hd w v h) hy)

/-! ### Retained-host transfer -/

variable [Fintype V] [Fintype W]

/-- **Edge-surgery transfer.** All host vertices are kept: the join has `|V| + |W|` vertices. -/
theorem cut_transfer {a s : ℕ} (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hG : TF G) (hH : TF H) (hc : ∀ x y, canonical G P x y → D x y)
    (hd : ∀ u v, H.Adj u v → Disjoint (P u) (P v)) (hold : OldTraces G H P (a + s))
    (hres : ResidualCert G D hD H P (a + s)) :
    TF (ext (cut G D hD) H (portRel P)) ∧ Cap (ext (cut G D hD) H (portRel P)) (a + s) ∧
      Fintype.card (V ⊕ W) = Fintype.card V + Fintype.card W ∧
      classicalRamsey 3 (a + 1) + Fintype.card W ≤ classicalRamsey 3 (a + s + 1) := by
  have hT := (cut_tf_iff hG hH hD P).2 ⟨hc, hd⟩
  have hC := cut_cap_iff.2 ⟨hold, hres⟩
  exact ⟨hT, hC, Fintype.card_sum, threshold_increment hn hT hC⟩

/-- **Obstruction form.** If the `s`-step gap is below `|W|`, then in every critical `G` every port
system disjoint along gadget edges (independence is not assumed) has an old obstruction or a
residual one at an edge inside a port. -/
theorem canonical_gap_obstruction {a s : ℕ}
    (hgap : classicalRamsey 3 (a + s + 1) < classicalRamsey 3 (a + 1) + Fintype.card W)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hG : TF G) (hH : TF H)
    (hd : ∀ u v, H.Adj u v → Disjoint (P u) (P v)) :
    (∃ I J, Indep G I ∧ Indep H J ∧ Disjoint I (U P J) ∧ a + s + 1 ≤ I.card + J.card) ∨
    ∃ J x y R, Indep H J ∧ Endpoint G (canonical G P) P J x y ∧
      EdgeResidual (cut G (canonical G P) (canonical_symm G P)) P J x y R ∧
      a + s + 1 ≤ R.card + 2 + J.card := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have h3 := (cut_transfer (hD := canonical_symm G P) (s := s) hn hG hH (fun _ _ h => h) hd
    (fun I J hI hJ hdis => by
      by_contra hlt
      exact h1 ⟨I, J, hI, hJ, hdis, by omega⟩)
    (fun J x y R hJ he hR => by
      by_contra hlt
      exact h2 ⟨J, x, y, R, hJ, he, hR, by omega⟩)).2.2.2
  omega

end residual
end traces

/-! ## Scope: surgery is a patch replacement on a cover of the deleted edges -/

/-- **Reduction.** If the vertices `u i` cover all deleted edges, the surgered join is isomorphic to
an ordinary join over the exterior `G - {u i}`, with the retained patch moved into the gadget.
A deleted star is thus the replacement of one vertex. -/
theorem surgery_iso_patch {ι : Type*} {G F : SimpleGraph V} (hFG : F ≤ G) (u : ι ↪ V)
    (hu : ∀ x y, G.Adj x y → ¬ F.Adj x y → x ∈ Set.range u ∨ y ∈ Set.range u)
    (H : SimpleGraph W) (R : V → W → Prop) :
    Nonempty (ext F H R ≃g ext (exterior G u) (ext (F.comap u) H fun i w => R (u i) w)
      (fun b => Sum.elim (fun i => F.Adj b.1 (u i)) (R b.1))) := by
  classical
  let e : (Outside u ⊕ (ι ⊕ W)) ≃ V ⊕ W :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.refl _) ((Equiv.ofInjective u u.injective).trans
        (Equiv.subtypeEquivRight fun _ => not_not.symm))).trans
        (Equiv.sumCompl fun v : V => v ∉ Set.range u)) (Equiv.refl _))
  refine ⟨(RelIso.symm ⟨e, ?_⟩)⟩
  have h1 : ∀ b, e (.inl b) = .inl b.1 := fun _ => rfl
  have h2 : ∀ i, e (.inr (.inl i)) = .inl (u i) := fun _ => rfl
  have h3 : ∀ w, e (.inr (.inr w)) = .inr w := fun _ => rfl
  have key : ∀ b b' : Outside u, F.Adj b.1 b'.1 ↔ G.Adj b.1 b'.1 := fun b b' =>
    ⟨fun h => hFG h, fun h => by
      by_contra h'
      exact (hu _ _ h h').elim b.2 b'.2⟩
  rintro (b | i | w) (b' | i' | w') <;>
    simp only [h1, h2, h3, ext_ll, ext_lr, ext_rl, ext_rr, Sum.elim_inl, Sum.elim_inr, comap_adj]
  · exact key b b'
  · exact F.adj_comm _ _

/-! ## Separation: one deleted edge admits a gadget that no port system admits -/

/-- The critical `(3,4)`-graph `C₈(1,4)`. -/
def wag : SimpleGraph (Fin 8) := ofEdges
  [(0, 1), (0, 4), (0, 7), (1, 2), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (5, 6), (6, 7), (3, 4)]
/-- `wag` without the edge `34`. -/
def wagF : SimpleGraph (Fin 8) := ofEdges
  [(0, 1), (0, 4), (0, 7), (1, 2), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (5, 6), (6, 7)]
instance : DecidableRel wag.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)
instance : DecidableRel wagF.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

def wagP : Fin 5 → Finset (Fin 8) := ![{3, 4}, {1, 7}, {2, 4}, {3, 5}, {0, 6}]

theorem wag_tf : TF wag := by unfold TF; decide +kernel
theorem wag_cap3 : Cap wag 3 := by unfold Cap Indep; decide +kernel

theorem wag_star : StarDeletion wag wagF 3 {4} where
  le := by
    have : ∀ u v, wagF.Adj u v → wag.Adj u v := by decide +kernel
    exact fun u v h => this u v h
  center := by decide +kernel
  leaf := by decide +kernel

/-- Every independent gadget set missed by `I` fits the target `4`. -/
def surgTest (I : Finset (Fin 8)) : Bool :=
  decide (∀ J : Finset (Fin 5), (∀ u ∈ J, ∀ v ∈ J, ¬ cyc5.Adj u v) →
    (∀ v ∈ I, ∀ w ∈ J, v ∉ wagP w) → I.card + J.card ≤ 4)

theorem surgTest_all : ∀ I : Finset (Fin 8), (∀ u ∈ I, ∀ v ∈ I, ¬ wagF.Adj u v) →
    surgTest I = true := by decide +kernel

/-- The surgery on `wag` with a `C₅` gadget works. -/
theorem wag_surgery : TF (ext wagF cyc5 (portRel wagP)) ∧ Cap (ext wagF cyc5 (portRel wagP)) 4 := by
  refine ⟨port_tf (tf_anti wag_star.le wag_tf) cyc5_tf ?_ ?_, ?_⟩
  · unfold Indep; decide +kernel
  · decide +kernel
  · rw [cap_ext_iff]
    exact fun I J hI hJ hd => of_decide_eq_true (surgTest_all I hI) J hJ hd

/-- The port of gadget vertex `0` is `{3,4}`, an edge of the host. -/
theorem wag_port_not_indep : ¬ Indep wag (wagP 0) := by unfold Indep; decide +kernel

def wagOpts : List (Finset (Fin 8)) :=
  [∅, {0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {0, 2}, {0, 3}, {0, 5}, {0, 6}, {1, 3}, {1, 4},
   {1, 6}, {1, 7}, {2, 4}, {2, 5}, {2, 7}, {3, 5}, {3, 6}, {4, 6}, {4, 7}, {5, 7}]
def wagTrip : List (Finset (Fin 8)) :=
  [{0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 3, 6}, {1, 4, 6}, {1, 4, 7}, {2, 4, 7}, {2, 5, 7}]
/-- `A ∪ B` meets every independent triple. -/
def hit (A B : Finset (Fin 8)) : Bool :=
  wagTrip.all fun M => decide (∃ x ∈ M, x ∈ A ∨ x ∈ B)

theorem wagOpts_mem : ∀ A : Finset (Fin 8), A.card ≤ 2 → (∀ u ∈ A, ∀ v ∈ A, ¬ wag.Adj u v) →
    A ∈ wagOpts := by decide +kernel

/-- `true` iff no five candidate ports satisfy all pentagon constraints. -/
def walkTest : Bool :=
  wagOpts.all fun A => wagOpts.all fun B => !hit A B || wagOpts.all fun C =>
    !hit B C || !decide (Disjoint C A) || wagOpts.all fun D =>
      !hit C D || !decide (Disjoint A D) || !decide (Disjoint D B) || wagOpts.all fun E =>
        !hit D E || !hit E A || !decide (Disjoint B E) || !decide (Disjoint E C)

theorem walkTest_true : walkTest = true := by decide +kernel

theorem wag_walk {A B C D E : Finset (Fin 8)} (hA : A ∈ wagOpts) (hB : B ∈ wagOpts)
    (hC : C ∈ wagOpts) (hD : D ∈ wagOpts) (hE : E ∈ wagOpts) (h1 : hit A B = true)
    (h2 : hit B C = true) (h3 : Disjoint C A) (h4 : hit C D = true) (h5 : Disjoint A D)
    (h6 : Disjoint D B) (h7 : hit D E = true) (h8 : hit E A = true) (h9 : Disjoint B E)
    (h10 : Disjoint E C) : False := by
  have t1 := List.all_eq_true.1 (List.all_eq_true.1 walkTest_true A hA) B hB
  rw [h1, Bool.not_true, Bool.false_or] at t1
  have t2 := List.all_eq_true.1 t1 C hC
  rw [h2, decide_eq_true h3, Bool.not_true, Bool.false_or, Bool.false_or] at t2
  have t3 := List.all_eq_true.1 t2 D hD
  rw [h4, decide_eq_true h5, decide_eq_true h6] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  have t4 := List.all_eq_true.1 t3 E hE
  rw [h7, h8, decide_eq_true h9, decide_eq_true h10] at t4
  exact absurd t4 (by decide)

/-- No port system attaches `C₅` to the intact host `wag` with allowance one. -/
theorem wag_no_ports (P : Fin 5 → Finset (Fin 8)) :
    ¬ (TF (ext wag cyc5 (portRel P)) ∧ Cap (ext wag cyc5 (portRel P)) 4) := by
  rintro ⟨hT, hC⟩
  obtain ⟨-, -, h1, h2⟩ := (ext_tf_iff _ _ _).1 hT
  have hP : ∀ w, Indep wag (P w) := fun w u hu v hv => h1 w u v hu hv
  have hdis : ∀ x y, cyc5.Adj x y → Disjoint (P x) (P y) := fun x y h =>
    Finset.disjoint_left.2 fun v hx hy => h2 v x y hx hy h
  have hhit := (cap_two_iff wag_cap3 cyc5_cap P).1 hC
  have nb : ∀ w : Fin 5, ∃ y z, cyc5.Adj w y ∧ cyc5.Adj w z ∧ y ≠ z ∧ ¬ cyc5.Adj y z := by
    decide +kernel
  have hsmall : ∀ w, P w ∈ wagOpts := by
    intro w
    refine wagOpts_mem _ ?_ (hP w)
    by_contra hlt
    obtain ⟨M, hM, hM3⟩ := exists_subset_card_eq (show 3 ≤ (P w).card by omega)
    obtain ⟨y, z, hy, hz, hyz, hn⟩ := nb w
    obtain ⟨v, hv⟩ := hhit M (indep_subset (hP w) hM) hM3 y z hyz hn
    rw [mem_inter, mem_union] at hv
    rcases hv.2 with h | h
    · exact Finset.disjoint_left.1 (hdis w y hy) (hM hv.1) h
    · exact Finset.disjoint_left.1 (hdis w z hz) (hM hv.1) h
  have htr : ∀ M ∈ wagTrip, (∀ u ∈ M, ∀ v ∈ M, ¬ wag.Adj u v) ∧ M.card = 3 := by decide +kernel
  have hh : ∀ x y, x ≠ y → ¬ cyc5.Adj x y → hit (P x) (P y) = true := by
    intro x y hxy hn
    simp only [hit, List.all_eq_true, decide_eq_true_eq]
    intro M hM
    obtain ⟨v, hv⟩ := hhit M (htr M hM).1 (htr M hM).2 x y hxy hn
    rw [mem_inter, mem_union] at hv
    exact ⟨v, hv.1, hv.2⟩
  exact wag_walk (hsmall 0) (hsmall 2) (hsmall 4) (hsmall 1) (hsmall 3)
    (hh 0 2 (by decide) (by decide)) (hh 2 4 (by decide) (by decide)) (hdis 4 0 (by decide))
    (hh 4 1 (by decide) (by decide)) (hdis 0 1 (by decide)) (hdis 1 2 (by decide))
    (hh 1 3 (by decide) (by decide)) (hh 3 0 (by decide) (by decide))
    (hdis 2 3 (by decide)) (hdis 3 4 (by decide))

/-- **The surgery criterion is strictly stronger than ordinary extension**: on `wag` with a `C₅`
gadget the canonical deletion for `wagP` succeeds, while no port system works without deletion. -/
theorem canonical_beats_ordinary :
    Cap (ext (cut wag (canonical wag wagP) (canonical_symm wag wagP)) cyc5 (portRel wagP)) 4 ∧
      ∀ P, ¬ (TF (ext wag cyc5 (portRel P)) ∧ Cap (ext wag cyc5 (portRel P)) 4) :=
  ⟨((exists_surgery_iff wag_tf cyc5_tf wagP 4).1
    ⟨wagF, wag_star.le, wag_surgery.1, wag_surgery.2⟩).2, wag_no_ports⟩

end Erdos544.Surgery
