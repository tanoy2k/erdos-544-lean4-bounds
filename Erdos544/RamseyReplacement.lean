import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Preorder.Finite

/-! Erdős 544: replacement gadget for triangle-free Ramsey graphs and the
structural consequences of a small gap R(3,k+1) - R(3,k). -/

open Finset

namespace Erdos544B

variable {V : Type*}

/-- Independence number at most `a`. -/
def IndepBound (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → s.card ≤ a

def TriFree (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False

/-- `A` is independent and any two members have no common neighbour outside `D`. -/
def PackingOff (G : SimpleGraph V) (D A : Finset V) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ∀ w, w ∉ D → ¬ (G.Adj u w ∧ G.Adj v w)

/-- Replace the anchors `A` by `K_{p+1,p+1}` minus a matching of size `p`. -/
def replace (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph ({x // x ∉ A} ⊕ (Bool × Option {x // x ∈ A})) where
  Adj x y := match x, y with
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr (_, some i) => G.Adj x i
    | .inr (_, some i), .inl x => G.Adj x i
    | .inl _, .inr (_, none) => False
    | .inr (_, none), .inl _ => False
    | .inr (b, i), .inr (c, j) => b ≠ c ∧ (i = j → i = none)
  symm := ⟨by
    rintro (x | ⟨b, _ | i⟩) (y | ⟨c, _ | j⟩) h <;> simp_all [G.adj_comm, eq_comm]⟩
  loopless := ⟨by
    rintro (x | ⟨b, _ | i⟩) h <;> simp_all⟩

theorem replace_triFree {G : SimpleGraph V} {A : Finset V} (hG : TriFree G)
    (hA : PackingOff G ∅ A) : TriFree (replace G A) := by
  have key : ∀ (i j : {x // x ∈ A}) (w : V), i ≠ j → G.Adj w i → G.Adj w j → False :=
    fun i j w hij h1 h2 => hA.2 i i.2 j j.2 (fun h => hij (Subtype.ext h)) w (by simp)
      ⟨h1.symm, h2.symm⟩
  rintro (x | ⟨b, _ | i⟩) (y | ⟨c, _ | j⟩) (z | ⟨d, _ | l⟩) h1 h2 h3 <;>
    simp only [replace] at h1 h2 h3 <;>
    first
    | exact h1.elim
    | exact h2.elim
    | exact h3.elim
    | exact hG _ _ _ h1 h2 h3
    | exact hG _ _ _ h1 h2 h3.symm
    | exact hG _ _ _ h1.symm h2.symm h3
    | exact key j l x (fun h => by simpa using h3.2 (by rw [h])) h1 h2
    | exact key i l y (fun h => by simpa using h2.2 (by rw [h])) h1 h3
    | exact key i j z (fun h => by simpa using h1.2 (by rw [h])) h2 h3
    | (obtain ⟨h1, -⟩ := h1
       obtain ⟨h2, -⟩ := h2
       obtain ⟨h3, -⟩ := h3
       revert h1 h2 h3
       cases b <;> cases c <;> cases d <;> simp)

theorem replace_indepBound {G : SimpleGraph V} {A : Finset V} {a : ℕ}
    (hG : IndepBound G a) (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) :
    IndepBound (replace G A) (a + 1) := by
  classical
  intro s hs
  set I : Finset V := s.toLeft.map (Function.Embedding.subtype _) with hI
  set F : Finset {x // x ∈ A} := univ.filter (fun i => ∀ x ∈ I, ¬ G.Adj x i) with hF
  have hIA : ∀ x ∈ I, x ∉ A := by
    intro x hx
    simp only [hI, mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have hIs : ∀ x (hx : x ∈ I), Sum.inl ⟨x, hIA x hx⟩ ∈ s := by
    intro x hx
    have := hx
    simp only [hI, mem_map, Function.Embedding.coe_subtype] at this
    obtain ⟨y, hy, rfl⟩ := this
    simpa using hy
  have hdisj : Disjoint I (F.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_map, Function.Embedding.coe_subtype] at hx'
    obtain ⟨y, -, rfl⟩ := hx'
    exact hIA _ hx y.2
  have h1 : I.card + F.card ≤ a := by
    have := hG (I ∪ F.map (Function.Embedding.subtype _)) (by
      intro x hx y hy hxy
      rw [mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hs _ (hIs x hx) _ (hIs y hy) hxy
      · simp only [mem_map, Function.Embedding.coe_subtype] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        exact (mem_filter.1 hj).2 x hx hxy
      · simp only [mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact (mem_filter.1 hj).2 y hy hxy.symm
      · simp only [mem_map, Function.Embedding.coe_subtype] at hx hy
        obtain ⟨j, hj, rfl⟩ := hx
        obtain ⟨l, hl, rfl⟩ := hy
        exact hA _ j.2 _ l.2 hxy)
    rw [card_union_of_disjoint hdisj] at this
    have e := card_map (Function.Embedding.subtype (· ∈ A)) (s := F)
    omega
  have hT : ∀ b i, (b, some i) ∈ s.toRight → i ∈ F := by
    intro b i hbi
    refine mem_filter.2 ⟨mem_univ _, fun x hx hxi => ?_⟩
    exact hs _ (hIs x hx) _ (mem_toRight.1 hbi) hxi
  have hTT : ∀ x ∈ s.toRight, ∀ y ∈ s.toRight, x.1 ≠ y.1 → x.2 = y.2 ∧ x.2 ≠ none := by
    rintro ⟨b, i⟩ hx ⟨c, j⟩ hy hne
    have h := hs _ (mem_toRight.1 hx) _ (mem_toRight.1 hy)
    simp only [replace, not_and, Classical.not_imp] at h
    exact h hne
  have h2 : s.toRight.card ≤ F.card + 1 := by
    by_cases hmix : ∃ x ∈ s.toRight, ∃ y ∈ s.toRight, x.1 ≠ y.1
    · obtain ⟨x, hx, y, hy, hne⟩ := hmix
      obtain ⟨hxy, hx0⟩ := hTT x hx y hy hne
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hx0
      have hiF : i ∈ F := hT x.1 i (by rw [← hi]; exact hx)
      have hsub : s.toRight ⊆ {(true, some i), (false, some i)} := by
        rintro ⟨c, j⟩ hz
        have hj : j = some i := by
          by_cases hc : c = x.1
          · have := hTT (c, j) hz y hy (by simpa [hc] using hne)
            simpa [← hxy, hi] using this.1
          · have := hTT (c, j) hz x hx hc
            simpa [hi] using this.1
        cases c <;> simp [hj]
      have := (card_le_card hsub).trans card_le_two
      have : 1 ≤ F.card := card_pos.2 ⟨i, hiF⟩
      omega
    · push Not at hmix
      have hinj : Set.InjOn Prod.snd (s.toRight : Set (Bool × Option {x // x ∈ A})) :=
        fun x hx y hy h => Prod.ext (hmix x hx y hy) h
      rw [← card_image_of_injOn hinj]
      calc _ ≤ (insert none (F.image some)).card := card_le_card (by
            intro o ho
            obtain ⟨⟨b, j⟩, hbj, rfl⟩ := mem_image.1 ho
            cases j with
            | none => simp
            | some j => simp [hT b j hbj])
        _ ≤ (F.image some).card + 1 := card_insert_le _ _
        _ ≤ F.card + 1 := by gcongr; exact card_image_le
  have h3 : s.toLeft.card = I.card := by rw [hI, card_map]
  have h4 := s.card_toLeft_add_card_toRight
  omega

theorem replace_card [Fintype V] [DecidableEq V] (A : Finset V) :
    Fintype.card ({x // x ∉ A} ⊕ (Bool × Option {x // x ∈ A})) =
      Fintype.card V + A.card + 2 := by
  have h : Fintype.card {x // x ∉ A} = Fintype.card V - A.card := by
    rw [Fintype.card_subtype_compl]; simp
  have := A.card_le_univ
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_option,
    Fintype.card_coe, h]
  omega

/-! ### Ramsey numbers (definition copied verbatim from formal-conjectures) -/

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (SimpleGraph.completeGraph (Fin k)) (SimpleGraph.completeGraph (Fin l))

theorem contained_iff {α : Type*} (C : SimpleGraph α) (k : ℕ) :
    (SimpleGraph.completeGraph (Fin k)).IsContained C ↔ ¬ C.CliqueFree k := 
  (SimpleGraph.not_cliqueFree_iff_top_isContained k).symm

theorem triFree_iff (G : SimpleGraph V) : TriFree G ↔ G.CliqueFree 3 := by
  classical
  constructor
  · intro h s hs
    obtain ⟨x, y, z, h1, h2, h3, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    exact h x y z h1 h2 h3
  · intro h x y z h1 h2 h3
    exact h _ (SimpleGraph.is3Clique_iff.2 ⟨x, y, z, h1, h2, h3, rfl⟩)

theorem indepBound_iff (G : SimpleGraph V) (a : ℕ) :
    IndepBound G a ↔ Gᶜ.CliqueFree (a + 1) := by
  constructor
  · intro h s hs
    have := h s (by
      intro x hx y hy hxy
      have := hs.isClique hx hy hxy.ne
      simp [hxy] at this)
    have := hs.card_eq
    omega
  · intro h s hs
    by_contra hc
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show a + 1 ≤ s.card by omega)
    exact h t ⟨fun x hx y hy hxy => by
      simp only [SimpleGraph.compl_adj]
      exact ⟨hxy, hs x (hts hx) y (hts hy)⟩, ht⟩

theorem card_le_of_bound [Fintype V] {G : SimpleGraph V} {a : ℕ} (h3 : TriFree G)
    (ha : IndepBound G a) : Fintype.card V ≤ a + a * a := by
  classical
  obtain ⟨I, hI⟩ := (Set.toFinite {s : Finset V | ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y}).exists_maximal
    ⟨∅, by simp⟩
  have hc : (univ : Finset V) ⊆ I ∪ I.biUnion (fun v => univ.filter (G.Adj v)) := by
    intro v _
    by_contra hv
    simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and, not_or, not_exists,
      not_and] at hv
    have hins : insert v I ∈ {s : Finset V | ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y} := by
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact hxy.ne rfl
      · exact hv.2 y hy hxy.symm
      · exact hv.2 x hx hxy
      · exact hI.prop x hx y hy hxy
    exact hv.1 (hI.le_of_ge hins (subset_insert _ _) (mem_insert_self _ _))
  have h1 := ha I hI.prop
  calc Fintype.card V = (univ : Finset V).card := rfl
    _ ≤ _ := card_le_card hc
    _ ≤ _ := card_union_le _ _
    _ ≤ I.card + I.card * a := by
      gcongr
      refine card_biUnion_le_card_mul _ _ _ (fun v _ => ha _ ?_)
      intro x hx y hy hxy
      exact h3 v x y (by simpa using hx) (by simpa using hy) hxy
    _ ≤ a + a * a := by gcongr

/-- Any triangle-free graph with independence number at most `a` is smaller than `R(3,a+1)`. -/
theorem card_lt_ramsey [Fintype V] {G : SimpleGraph V} {a : ℕ} (h3 : TriFree G)
    (ha : IndepBound G a) : Fintype.card V < classicalRamsey 3 (a + 1) := by
  classical
  unfold classicalRamsey graphRamsey
  set S := { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
    (SimpleGraph.completeGraph (Fin 3)).IsContained C ∨
    (SimpleGraph.completeGraph (Fin (a + 1))).IsContained Cᶜ } with hS
  have hne : S.Nonempty := by
    refine ⟨a + a * a + 1, fun C => ?_⟩
    rw [contained_iff, contained_iff, ← triFree_iff, ← indepBound_iff]
    by_contra hcon
    push Not at hcon
    have := card_le_of_bound hcon.1 hcon.2
    simp at this
  by_contra hlt
  push Not at hlt
  have hmem := Nat.sInf_mem hne
  obtain ⟨f⟩ : Nonempty (Fin (sInf S) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hlt)
  have := hmem (G.comap f)
  rw [contained_iff, contained_iff, ← triFree_iff, ← indepBound_iff] at this
  rcases this with h | h
  · exact h (fun x y z h1 h2 h3' => h3 _ _ _ h1 h2 h3')
  · refine h (fun s hs => ?_)
    rw [← card_map f]
    refine ha _ ?_
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
    exact hs x' hx' y' hy' hxy

/-- Extremal graphs exist: for `n < R(3,a+1)` some graph on `Fin n` avoids both. -/
theorem exists_of_lt_ramsey {a n : ℕ} (h : n < classicalRamsey 3 (a + 1)) :
    ∃ G : SimpleGraph (Fin n), TriFree G ∧ IndepBound G a := by
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_forall, not_or, contained_iff, not_not] at this
  obtain ⟨C, h1, h2⟩ := this
  exact ⟨C, (triFree_iff C).2 h1, (indepBound_iff C a).2 h2⟩

/-- **Replacement theorem**, net gain `p + 2`. -/
theorem replacement [Fintype V] {G : SimpleGraph V} {a : ℕ} {A : Finset V}
    (h3 : TriFree G) (ha : IndepBound G a) (hA : PackingOff G ∅ A) :
    Fintype.card V + A.card + 2 < classicalRamsey 3 (a + 2) := by
  classical
  rw [← replace_card A]
  exact card_lt_ramsey (replace_triFree h3 hA) (replace_indepBound ha hA.1)

/-- **Replacement theorem with deletion**, net gain `p + 2 - |D|`. -/
theorem replacement_deletion [Fintype V] {G : SimpleGraph V} {a : ℕ} {D A : Finset V}
    (h3 : TriFree G) (ha : IndepBound G a) (hDA : Disjoint D A) (hA : PackingOff G D A) :
    Fintype.card V + A.card + 2 < classicalRamsey 3 (a + 2) + D.card := by
  classical
  let f : {x // x ∉ D} ↪ V := Function.Embedding.subtype _
  let A' : Finset {x // x ∉ D} := A.subtype (· ∉ D)
  have hc : A'.card = A.card := by
    rw [card_subtype, filter_true_of_mem]
    exact fun x hx hxD => (Finset.disjoint_left.1 hDA) hxD hx
  have h := replacement (G := G.comap f) (a := a) (A := A')
    (fun x y z h1 h2 h3' => h3 _ _ _ h1 h2 h3')
    (fun s hs => by
      rw [← card_map f]
      refine ha _ ?_
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_map.1 hy
      exact hs x' hx' y' hy' hxy)
    ⟨fun u hu v hv => hA.1 _ (mem_subtype.1 hu) _ (mem_subtype.1 hv),
     fun u hu v hv huv w _ => hA.2 _ (mem_subtype.1 hu) _ (mem_subtype.1 hv)
      (fun e => huv (Subtype.ext e)) w w.2⟩
  have h2 : Fintype.card {x // x ∉ D} = Fintype.card V - D.card := by
    rw [Fintype.card_subtype_compl]; simp
  have := D.card_le_univ
  omega

/-- The classical bound `R(3,k+1) ≥ R(3,k) + 3`, `k = a+1 ≥ 2`. -/
theorem gap_ge_three {a : ℕ} (ha : 1 ≤ a) :
    classicalRamsey 3 (a + 1) + 3 ≤ classicalRamsey 3 (a + 2) := by
  have h1 : 1 < classicalRamsey 3 (a + 1) := by
    have := card_lt_ramsey (V := Fin 1) (G := ⊥) (a := a) (fun x y z h => by simp at h)
      (fun s _ => (card_le_univ s).trans (by simpa using ha))
    simpa using this
  obtain ⟨n, hn⟩ : ∃ n, classicalRamsey 3 (a + 1) = n + 2 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  obtain ⟨G, h3, hI⟩ := exists_of_lt_ramsey (a := a) (n := n + 1) (by omega)
  have := replacement (A := {(0 : Fin (n + 1))}) h3 hI
    ⟨by simp, by simp +contextual⟩
  simp at this
  omega

section Extremal

variable [Fintype V] {G : SimpleGraph V} {a m : ℕ}

/-- **Trimming obstruction**: if the gap at `k = a+1` is below `m`, then any spanning
subgraph of an extremal graph having a packing of `m - 2` anchors has an independent
set of size `k`, and this set splits as `I ∪ J`, `J` anchors. -/
theorem trimming_obstruction [DecidableEq V] (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) {G' : SimpleGraph V} (hle : G' ≤ G) {A : Finset V}
    (hA : PackingOff G' ∅ A) (hp : m ≤ A.card + 2) :
    ∃ J ⊆ A, ∃ I : Finset V, Disjoint I A ∧ a + 1 ≤ I.card + J.card ∧
      (∀ x ∈ I, ∀ y ∈ I, ¬ G'.Adj x y) ∧ ∀ x ∈ I, ∀ y ∈ J, ¬ G'.Adj x y := by
  have hnot : ¬ IndepBound G' a := by
    intro hb
    have := replacement (fun x y z h1 h2 h3' => h3 x y z (hle h1) (hle h2) (hle h3')) hb hA
    omega
  unfold IndepBound at hnot
  push Not at hnot
  obtain ⟨s, hs, hc⟩ := hnot
  refine ⟨s ∩ A, inter_subset_right, s \ A, sdiff_disjoint, ?_, ?_, ?_⟩
  · have := card_sdiff_add_card_inter s A
    omega
  · exact fun x hx y hy => hs x (mem_sdiff.1 hx).1 y (mem_sdiff.1 hy).1
  · exact fun x hx y hy => hs x (mem_sdiff.1 hx).1 y (mem_inter.1 hy).1

/-- Under gap `< m`, deleting `q` vertices cannot separate `m+q-2` independent anchors. -/
theorem conflict_after_deletion (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) {D A : Finset V} (hDA : Disjoint D A)
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) (hp : m + D.card ≤ A.card + 2) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ w ∉ D, G.Adj u w ∧ G.Adj v w := by
  by_contra hcon
  push Not at hcon
  have := replacement_deletion h3 hI hDA
    ⟨hA, fun u hu v hv huv w hw h => hcon u hu v hv huv w hw h.1 h.2⟩
  omega

/-- **Shared-neighbourhood expansion**: `|A| + 3 ≤ m + #{w : |N(w) ∩ A| ≥ 2}`. -/
theorem shared_expansion [DecidableEq V] [DecidableRel G.Adj]
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) {A : Finset V}
    (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) :
    A.card + 3 ≤ m + (univ.filter (fun w => 2 ≤ (A.filter (G.Adj w)).card)).card := by
  have hD : ∀ w, w ∈ univ.filter (fun w => 2 ≤ (A.filter (G.Adj w)).card) ↔
      ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj u w ∧ G.Adj v w := by
    intro w
    simp only [mem_filter, mem_univ, true_and]
    rw [show (2 ≤ (A.filter (G.Adj w)).card) ↔ 1 < (A.filter (G.Adj w)).card from Iff.rfl,
      one_lt_card]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      rw [mem_filter] at hu hv
      exact ⟨u, hu.1, v, hv.1, huv, hu.2.symm, hv.2.symm⟩
    · rintro ⟨u, hu, v, hv, huv, h1, h2⟩
      exact ⟨u, mem_filter.2 ⟨hu, h1.symm⟩, v, mem_filter.2 ⟨hv, h2.symm⟩, huv⟩
  have := replacement_deletion (D := univ.filter (fun w => 2 ≤ (A.filter (G.Adj w)).card))
    (A := A) h3 hI
    (by
      rw [Finset.disjoint_left]
      intro w hw hwA
      obtain ⟨u, hu, -, -, -, h, -⟩ := (hD w).1 hw
      exact hA u hu w hwA h)
    ⟨hA, fun u hu v hv huv w hw h => hw ((hD w).2 ⟨u, hu, v, hv, huv, h⟩)⟩
  omega

/-- **Local four-cycle density**: under gap `< m`, among any `m-1` neighbours of any
vertex `w`, two have a second common neighbour. -/
theorem local_fourCycle (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) (w : V) {A : Finset V}
    (hA : ∀ u ∈ A, G.Adj w u) (hp : m ≤ A.card + 1) :
    ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ∃ x, x ≠ w ∧ G.Adj u x ∧ G.Adj v x := by
  obtain ⟨u, hu, v, hv, huv, x, hx, h⟩ := conflict_after_deletion (D := {w}) hn hgap h3 hI
    (by simpa using fun h => (hA w h).ne rfl)
    (fun u hu v hv h => h3 w u v (hA u hu) (hA v hv) h) (by simpa using hp)
  exact ⟨u, hu, v, hv, huv, x, by simpa using hx, h⟩

/-- **Gap three forces edge-criticality**: for every edge `uv` of every extremal graph there is
an independent set of size `k-2 = a-1` missing `u`, `v` and both neighbourhoods. -/
theorem edge_critical [DecidableEq V] (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + 4)
    (h3 : TriFree G) (hI : IndepBound G a) {u v : V} (huv : G.Adj u v) :
    ∃ W : Finset V, a ≤ W.card + 1 ∧ u ∉ W ∧ v ∉ W ∧
      (∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y) ∧ ∀ x ∈ W, ¬ G.Adj u x ∧ ¬ G.Adj v x := by
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hadj : ∀ x y, G.Adj x y → ¬ G'.Adj x y → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    intro x y h h'
    by_contra hc
    exact h' (by simp only [G', SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff]; exact ⟨h, hc⟩)
  have huv' : ¬ G'.Adj u v := by simp [G', SimpleGraph.deleteEdges_adj]
  have hpack : PackingOff G' ∅ {u, v} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy h
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact h.ne rfl
      · exact huv' h
      · exact huv' h.symm
      · exact h.ne rfl
    · intro x hx y hy hne w _ h
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact h3 _ _ _ huv (hle h.1) (hle h.2)
      · exact h3 _ _ _ huv (hle h.2) (hle h.1)
      · exact hne rfl
  have hnot : ¬ IndepBound G' a := by
    intro hb
    have := replacement (fun x y z h1 h2 h3' => h3 x y z (hle h1) (hle h2) (hle h3')) hb hpack
    rw [card_pair huv.ne] at this
    omega
  unfold IndepBound at hnot
  push Not at hnot
  obtain ⟨s, hs, hc⟩ := hnot
  have hmem : u ∈ s ∧ v ∈ s := by
    by_contra hcon
    have := hI s (fun x hx y hy h => by
      rcases hadj x y h (hs x hx y hy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcon ⟨hx, hy⟩
      · exact hcon ⟨hy, hx⟩)
    omega
  refine ⟨(s.erase u).erase v, ?_, by simp, by simp, ?_, ?_⟩
  · have h1 := card_erase_of_mem hmem.1
    have h2 := card_erase_of_mem (mem_erase.2 ⟨huv.ne', hmem.2⟩)
    omega
  · intro x hx y hy h
    simp only [mem_erase] at hx hy
    rcases hadj x y h (hs x hx.2.2 y hy.2.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx.2.1 rfl
    · exact hx.1 rfl
  · intro x hx
    simp only [mem_erase] at hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases hadj u x h (hs u hmem.1 x hx.2.2) with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hx.1 rfl
      · exact hx.2.1 rfl
    · rcases hadj v x h (hs v hmem.2 x hx.2.2) with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hx.1 rfl
      · exact hx.2.1 rfl

end Extremal

/-- **Optimality barrier for profile-blind gadgets.** `Γ` replaces the anchors `ι`; each
gadget vertex inherits the full port of one anchor or none. `conf i j` means the ports of
`i`, `j` meet (reflexive: ports nonempty), so gadget edges need non-conflicting ports.
If the bound is required for every availability set `F`, the net gain is at most
`2 + ` the size of some conflict-free anchor set, exactly what `replacement` achieves. -/
theorem profile_blind_barrier {Γ ι : Type*} [Fintype Γ] [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph Γ) (hH : TriFree H) (port : Γ → Option ι) (conf : ι → ι → Prop)
    (hrefl : ∀ i, conf i i)
    (hedge : ∀ x y i j, port x = some i → port y = some j → conf i j → ¬ H.Adj x y)
    (hblind : ∀ (F : Finset ι) (s : Finset Γ), (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) →
      (∀ x ∈ s, ∀ i, port x = some i → i ∈ F) → s.card ≤ F.card + 1) :
    ∃ S : Finset ι, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ conf i j) ∧
      Fintype.card Γ ≤ Fintype.card ι + S.card + 2 := by
  classical
  let c : Option ι → Finset Γ := fun o => univ.filter (fun x => port x = o)
  have hc : ∀ o x, x ∈ c o ↔ port x = o := fun o x => by simp [c]
  have h2 : ∀ i, (c (some i)).card ≤ 2 := fun i => by
    have := hblind {i} (c (some i))
      (fun x hx y hy => hedge x y i i ((hc _ _).1 hx) ((hc _ _).1 hy) (hrefl i))
      (fun x hx j hj => by
        rw [(hc _ _).1 hx] at hj
        simpa using hj.symm)
    simpa using this
  have h0 : (c none).card ≤ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.1 hcon
    have adj : ∀ x y, x ∈ c none → y ∈ c none → x ≠ y → H.Adj x y := by
      intro x y hx hy hne
      by_contra hn
      have := hblind ∅ {x, y} (by
        intro p hp q hq h
        simp only [mem_insert, mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact h.ne rfl
        · exact hn h
        · exact hn h.symm
        · exact h.ne rfl) (by
        intro p hp i hi
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · rw [(hc _ _).1 hx] at hi; cases hi
        · rw [(hc _ _).1 hy] at hi; cases hi)
      rw [card_pair hne] at this
      simp at this
    exact hH x y z (adj x y hx hy hxy) (adj x z hx hz hxz) (adj y z hy hz hyz)
  refine ⟨univ.filter (fun i => (c (some i)).card = 2), ?_, ?_⟩
  · intro i hi j hj hij hcf
    simp only [mem_filter, mem_univ, true_and] at hi hj
    have hd : Disjoint (c (some i)) (c (some j)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact hij (Option.some.inj (((hc _ _).1 hx).symm.trans ((hc _ _).1 hy)))
    have := hblind {i, j} (c (some i) ∪ c (some j)) (by
      intro x hx y hy h
      rw [mem_union, hc, hc] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hedge x y i i hx hy (hrefl i) h
      · exact hedge x y i j hx hy hcf h
      · exact hedge y x i j hy hx hcf h.symm
      · exact hedge x y j j hx hy (hrefl j) h) (by
      intro x hx l hl
      rw [mem_union, hc, hc] at hx
      rcases hx with hx | hx <;> rw [hx] at hl <;> cases hl <;> simp)
    rw [card_union_of_disjoint hd, hi, hj, card_pair hij] at this
    omega
  · have hsum : Fintype.card Γ = ∑ o : Option ι, (c o).card :=
      Finset.card_eq_sum_card_fiberwise (fun x _ => by simp)
    rw [hsum, Fintype.sum_option]
    have : ∑ i, (c (some i)).card ≤ ∑ i : ι, (1 + if (c (some i)).card = 2 then 1 else 0) :=
      sum_le_sum (fun i _ => by have := h2 i; split_ifs <;> omega)
    rw [sum_add_distrib, sum_boole] at this
    simp only [sum_const, card_univ, smul_eq_mul, mul_one, Nat.cast_id] at this
    omega

/-! ### Split-port palettes

`P` is a finite palette of ports `S p ⊆ V`, with a gadget graph `H` on `P`. Drawing `m` ports
with repetition gives an `m`-vertex extension. -/

/-- Glue a palette to the host. -/
def glue {P : Type*} (G : SimpleGraph V) (H : SimpleGraph P) (S : P → V → Prop) :
    SimpleGraph (V ⊕ P) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr p, .inr q => H.Adj p q
    | .inl v, .inr p => S p v
    | .inr p, .inl v => S p v
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact SimpleGraph.irrefl _ h⟩

/-- Triangle-freeness conditions on a palette. -/
structure Admissible {P : Type*} (G : SimpleGraph V) (H : SimpleGraph P) (S : P → V → Prop) :
    Prop where
  tri : TriFree H
  port : ∀ p u v, S p u → S p v → ¬ G.Adj u v
  edge : ∀ p q v, H.Adj p q → S p v → S q v → False

theorem glue_triFree {P : Type*} {G : SimpleGraph V} {H : SimpleGraph P} {S : P → V → Prop}
    (hG : TriFree G) (h : Admissible G H S) : TriFree (glue G H S) := by
  rintro (x | x) (y | y) (z | z) h1 h2 h3 <;> simp only [glue] at h1 h2 h3
  · exact hG _ _ _ h1 h2 h3
  · exact h.port _ _ _ h2 h3 h1
  · exact h.port _ _ _ h1 h3 h2
  · exact h.edge _ _ _ h3 h1 h2
  · exact h.port _ _ _ h1 h2 h3
  · exact h.edge _ _ _ h2 h1 h3
  · exact h.edge _ _ _ h1 h2 h3
  · exact h.tri _ _ _ h1 h2 h3

/-- A tuple of ports is bad: `H`-independent, and jointly missing an independent host set of
size at least `a + 2 - r`. -/
def BadTuple {P : Type*} (G : SimpleGraph V) (H : SimpleGraph P) (S : P → V → Prop) (a r : ℕ)
    (g : Fin r → P) : Prop :=
  (∀ i j, ¬ H.Adj (g i) (g j)) ∧ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
    (∀ i, ∀ v ∈ I, ¬ S (g i) v) ∧ a + 2 ≤ I.card + r

/-- Every `m`-tuple of ports contains a bad sub-tuple, when `R(3,a+2) ≤ |V| + m`. -/
theorem exists_bad_subtuple [Fintype V] {P : Type*} {G : SimpleGraph V} {H : SimpleGraph P}
    {S : P → V → Prop} {a m : ℕ} (hG : TriFree G) (hI : IndepBound G a)
    (h : Admissible G H S) (hR : classicalRamsey 3 (a + 2) ≤ Fintype.card V + m)
    (f : Fin m → P) :
    ∃ X : Finset (Fin m), 2 ≤ X.card ∧
      BadTuple G H S a X.card (f ∘ X.orderEmbOfFin rfl) := by
  classical
  have h' : Admissible G (H.comap f) (fun i => S (f i)) :=
    ⟨fun x y z h1 h2 h3 => h.tri _ _ _ h1 h2 h3, fun p => h.port _, fun p q => h.edge _ _⟩
  have hnot : ¬ IndepBound (glue G (H.comap f) (fun i => S (f i))) (a + 1) := by
    intro hb
    have := card_lt_ramsey (glue_triFree hG h') hb
    rw [Fintype.card_sum, Fintype.card_fin] at this
    have e : classicalRamsey 3 (a + 1 + 1) = classicalRamsey 3 (a + 2) := rfl
    omega
  unfold IndepBound at hnot
  push Not at hnot
  obtain ⟨s, hs, hc⟩ := hnot
  have hcard := s.card_toLeft_add_card_toRight
  have hL : ∀ x ∈ s.toLeft, ∀ y ∈ s.toLeft, ¬ G.Adj x y := fun x hx y hy =>
    hs _ (mem_toLeft.1 hx) _ (mem_toLeft.1 hy)
  have := hI _ hL
  refine ⟨s.toRight, by omega, fun i j => ?_, s.toLeft, hL, fun i v hv => ?_, by omega⟩
  · exact hs _ (mem_toRight.1 (orderEmbOfFin_mem _ rfl i)) _
      (mem_toRight.1 (orderEmbOfFin_mem _ rfl j))
  · exact hs _ (mem_toLeft.1 hv) _ (mem_toRight.1 (orderEmbOfFin_mem _ rfl i))

/-! ### Product-measure counting -/

theorem sum_prod_eq_one {P κ : Type*} [Fintype P] [Fintype κ] [DecidableEq κ] {μ : P → ℝ}
    (h1 : ∑ p, μ p = 1) : ∑ g : κ → P, ∏ i, μ (g i) = 1 := by
  classical
  have := Finset.prod_univ_sum (fun _ : κ => (univ : Finset P)) (fun _ p => μ p)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [h1]

theorem marginal {P κ ι : Type*} [Fintype P] [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {μ : P → ℝ}
    (h1 : ∑ p, μ p = 1) (e : κ ↪ ι) (φ : (κ → P) → ℝ) :
    ∑ f : ι → P, φ (f ∘ e) * ∏ i, μ (f i) = ∑ g : κ → P, φ g * ∏ i, μ (g i) := by
  classical
  let C := {x : ι // x ∉ Set.range e}
  let σ : κ ⊕ C ≃ ι := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range e))
  have hσ : ∀ k, σ (.inl k) = e k := fun k => rfl
  let τ : (ι → P) ≃ (κ → P) × (C → P) :=
    (Equiv.arrowCongr σ.symm (Equiv.refl P)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hτ1 : ∀ f, (τ f).1 = f ∘ e := fun f => by
    funext k; exact congrArg f (hσ k)
  have hprod : ∀ f : ι → P, ∏ i, μ (f i) =
      (∏ i, μ ((τ f).1 i)) * ∏ c, μ ((τ f).2 c) := fun f => by
    rw [← Fintype.prod_equiv σ (fun x => μ (f (σ x))) _ (fun _ => rfl), Fintype.prod_sum_type]
    rfl
  rw [Fintype.sum_equiv τ _
    (fun x : (κ → P) × (C → P) => φ x.1 * ((∏ i, μ (x.1 i)) * ∏ c, μ (x.2 c)))
    (fun f => by rw [hprod f, hτ1 f]), Fintype.sum_prod_type]
  refine sum_congr rfl (fun g _ => ?_)
  simp_rw [← mul_assoc]
  rw [← mul_sum, sum_prod_eq_one h1, mul_one]

open Classical in
/-- `μ^r`-mass of the bad `r`-tuples. -/
noncomputable def badMass {P : Type*} [Fintype P] (μ : P → ℝ) (r : ℕ)
    (bad : (Fin r → P) → Prop) : ℝ :=
  ∑ g : Fin r → P, (if bad g then 1 else 0) * ∏ i, μ (g i)

/-- Abstract counting: if every `m`-tuple has a bad sub-tuple of length at least two, then
`∑_{r=2}^m C(m,r) μ^r(bad_r) ≥ 1`. -/
theorem tuple_supersaturation {P : Type*} [Fintype P] {μ : P → ℝ} (h0 : ∀ p, 0 ≤ μ p)
    (h1 : ∑ p, μ p = 1) (m : ℕ) (bad : ∀ r, (Fin r → P) → Prop)
    (h : ∀ f : Fin m → P, ∃ X : Finset (Fin m), 2 ≤ X.card ∧
      bad X.card (f ∘ X.orderEmbOfFin rfl)) :
    1 ≤ ∑ r ∈ Icc 2 m, (m.choose r : ℝ) * badMass μ r (bad r) := by
  classical
  have hnn : ∀ f : Fin m → P, 0 ≤ ∏ i, μ (f i) := fun f => prod_nonneg (fun i _ => h0 _)
  let w : ℕ → ℝ := fun r => if 2 ≤ r then badMass μ r (bad r) else 0
  have key : ∀ X : Finset (Fin m), 2 ≤ X.card →
      ∑ f : Fin m → P, (if bad X.card (f ∘ X.orderEmbOfFin rfl) then (1 : ℝ) else 0) *
        ∏ i, μ (f i) = w X.card := fun X hX => by
    have := marginal h1 (X.orderEmbOfFin rfl).toEmbedding
      (fun g => if bad X.card g then (1 : ℝ) else 0)
    have hw : w X.card = badMass μ X.card (bad X.card) := ite_eq_left hX
    rw [hw, badMass]
    convert this using 2
  calc (1 : ℝ) = ∑ f : Fin m → P, ∏ i, μ (f i) := (sum_prod_eq_one h1).symm
    _ ≤ ∑ f : Fin m → P, ∑ X ∈ univ.filter (fun X : Finset (Fin m) => 2 ≤ X.card),
          (if bad X.card (f ∘ X.orderEmbOfFin rfl) then (1 : ℝ) else 0) * ∏ i, μ (f i) := by
        refine sum_le_sum (fun f _ => ?_)
        obtain ⟨X, hX, hb⟩ := h f
        have := single_le_sum (s := univ.filter (fun X : Finset (Fin m) => 2 ≤ X.card))
          (f := fun X => (if bad X.card (f ∘ X.orderEmbOfFin rfl) then (1 : ℝ) else 0) *
            ∏ i, μ (f i))
          (fun Y _ => mul_nonneg (by split_ifs <;> norm_num) (hnn f))
          (mem_filter.2 ⟨mem_univ X, hX⟩)
        simpa [hb] using this
    _ = ∑ X ∈ univ.filter (fun X : Finset (Fin m) => 2 ≤ X.card), w X.card := by
        rw [sum_comm]
        exact sum_congr rfl (fun X hX => key X (mem_filter.1 hX).2)
    _ = ∑ X ∈ (univ : Finset (Fin m)).powerset, w X.card := by
        rw [powerset_univ, sum_filter]
        exact sum_congr rfl (fun X _ => by by_cases hX : 2 ≤ X.card <;> simp [w, hX])
    _ = ∑ r ∈ range (m + 1), (m.choose r : ℝ) * w r := by
        rw [sum_powerset_apply_card]; simp
    _ = ∑ r ∈ Icc 2 m, (m.choose r : ℝ) * badMass μ r (bad r) := by
        have : Icc 2 m = (range (m + 1)).filter (2 ≤ ·) := by
          ext r; simp only [mem_Icc, mem_filter, mem_range]; omega
        rw [this, sum_filter]
        exact sum_congr rfl (fun r _ => by by_cases hr : 2 ≤ r <;> simp [w, hr])

open Classical in
/-- Independent host sets of size at least `a + 2 - r`. -/
noncomputable def nearMax [Fintype V] (G : SimpleGraph V) (a r : ℕ) : Finset (Finset V) :=
  univ.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ a + 2 ≤ I.card + r)

open Classical in
/-- Mass of the ports missing `I`. -/
noncomputable def missProb {P : Type*} [Fintype P] (μ : P → ℝ) (S : P → V → Prop)
    (I : Finset V) : ℝ := ∑ p ∈ univ.filter (fun p => ∀ v ∈ I, ¬ S p v), μ p

section Palette

variable [Fintype V] {P : Type*} [Fintype P] {G : SimpleGraph V} {H : SimpleGraph P}
  {S : P → V → Prop} {a m : ℕ} {μ : P → ℝ}

/-- **Palette supersaturation.** -/
theorem palette_supersaturation (hG : TriFree G) (hI : IndepBound G a) (h : Admissible G H S)
    (hR : classicalRamsey 3 (a + 2) ≤ Fintype.card V + m)
    (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1) :
    1 ≤ ∑ r ∈ Icc 2 m, (m.choose r : ℝ) * badMass μ r (BadTuple G H S a r) :=
  tuple_supersaturation h0 h1 m _ (exists_bad_subtuple hG hI h hR)

/-- **Transversal/entropy obstruction**: if `R(3,a+2) ≤ |V|+m`, every distribution on every
admissible palette satisfies `∑_{r=2}^m C(m,r) ∑_{I ∈ nearMax r} Pr[port misses I]^r ≥ 1`. -/
theorem entropy_obstruction (hG : TriFree G) (hI : IndepBound G a) (h : Admissible G H S)
    (hR : classicalRamsey 3 (a + 2) ≤ Fintype.card V + m)
    (h0 : ∀ p, 0 ≤ μ p) (h1 : ∑ p, μ p = 1) :
    1 ≤ ∑ r ∈ Icc 2 m, (m.choose r : ℝ) * ∑ I ∈ nearMax G a r, missProb μ S I ^ r := by
  classical
  refine (palette_supersaturation hG hI h hR h0 h1).trans (sum_le_sum fun r _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hpow : ∀ I : Finset V, missProb μ S I ^ r =
      ∑ g : Fin r → P, (if ∀ i, ∀ v ∈ I, ¬ S (g i) v then (1 : ℝ) else 0) * ∏ i, μ (g i) := by
    intro I
    have := Finset.prod_univ_sum
      (fun _ : Fin r => univ.filter (fun p => ∀ v ∈ I, ¬ S p v)) (fun _ p => μ p)
    rw [prod_const, card_univ, Fintype.card_fin] at this
    have e : missProb μ S I = ∑ p ∈ univ.filter (fun p => ∀ v ∈ I, ¬ S p v), μ p := by
      unfold missProb; congr!
    rw [e, this]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp [Fintype.mem_piFinset]
  simp_rw [hpow]
  rw [sum_comm]
  unfold badMass
  refine sum_le_sum (fun g _ => ?_)
  have hnn : 0 ≤ ∏ i, μ (g i) := prod_nonneg (fun i _ => h0 _)
  have hterm : ∀ I ∈ nearMax G a r, 0 ≤
      (if ∀ i, ∀ v ∈ I, ¬ S (g i) v then (1 : ℝ) else 0) * ∏ i, μ (g i) :=
    fun I _ => mul_nonneg (by split_ifs <;> norm_num) hnn
  by_cases hb : BadTuple G H S a r g
  · obtain ⟨I, hI1, hI2, hI3⟩ := hb.2
    have := single_le_sum hterm
      (show I ∈ nearMax G a r from mem_filter.2 ⟨mem_univ _, hI1, hI3⟩)
    rw [ite_eq_left hI2] at this
    simpa [hb] using this
  · simpa [hb] using sum_nonneg hterm

end Palette

/-! ### The twin palette: ports are the neighbourhoods of the host itself -/

theorem twin_admissible {G : SimpleGraph V} (hG : TriFree G) :
    Admissible G G (fun p v => G.Adj p v) :=
  ⟨hG, fun p u v h1 h2 h3 => hG p u v h1 h2 h3, fun p q v h1 h2 h3 => hG p q v h1 h2 h3⟩

/-- An `r`-tuple of host vertices lies in an independent set of size at least `a + 2 - r`. -/
def NearMaxTuple (G : SimpleGraph V) (a r : ℕ) (g : Fin r → V) : Prop :=
  ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ (∀ i, g i ∈ I) ∧ a + 2 ≤ I.card + r

theorem twin_bad_iff (G : SimpleGraph V) (a r : ℕ) (g : Fin r → V) :
    BadTuple G G (fun p v => G.Adj p v) a r g ↔ NearMaxTuple G a r g := by
  classical
  constructor
  · rintro ⟨h1, I, h2, h3, h4⟩
    refine ⟨I ∪ univ.image g, ?_, fun i => by simp, ?_⟩
    · intro x hx y hy
      simp only [mem_union, mem_image, mem_univ, true_and] at hx hy
      rcases hx with hx | ⟨i, rfl⟩ <;> rcases hy with hy | ⟨j, rfl⟩
      · exact h2 x hx y hy
      · exact fun h => h3 j x hx h.symm
      · exact h3 i y hy
      · exact h1 i j
    · have := card_le_card (subset_union_left (s₁ := I) (s₂ := univ.image g))
      omega
  · rintro ⟨I, h2, h3, h4⟩
    exact ⟨fun i j => h2 _ (h3 i) _ (h3 j), I, h2, fun i v hv => h2 _ (h3 i) _ hv, h4⟩

section Twin

variable [Fintype V] {G : SimpleGraph V} {a m : ℕ}

/-- **Twin theorem**: under gap `< m`, any `m` vertices (repetition allowed, edges allowed) of any
extremal graph contain `r ≥ 2` positions lying in an independent set of size `≥ a + 2 - r`. -/
theorem twin_tuple (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) (f : Fin m → V) :
    ∃ X : Finset (Fin m), 2 ≤ X.card ∧ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      (∀ i ∈ X, f i ∈ I) ∧ a + 2 ≤ I.card + X.card := by
  obtain ⟨X, hX, hb⟩ := exists_bad_subtuple h3 hI (twin_admissible h3) (by omega) f
  obtain ⟨I, h1, h2, h4⟩ := (twin_bad_iff _ _ _ _).1 hb
  refine ⟨X, hX, I, h1, fun i hi => ?_, h4⟩
  have : i ∈ Set.range (X.orderEmbOfFin rfl) := by simpa using hi
  obtain ⟨j, rfl⟩ := this
  exact h2 j

/-- Every vertex of an extremal graph lies in an independent set of size `≥ a + 2 - m`. -/
theorem vertex_nearMax (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) (v : V) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ v ∈ I ∧ a + 2 ≤ I.card + m := by
  obtain ⟨X, hX, I, h1, h2, h4⟩ := twin_tuple hn hgap h3 hI (fun _ => v)
  obtain ⟨i, hi⟩ := card_pos.1 (show 0 < X.card by omega)
  have := X.card_le_univ
  rw [Fintype.card_fin] at this
  exact ⟨I, h1, h2 i hi, by omega⟩

/-- **Co-near-maximum graph has independence number `< m`**: any `m` distinct vertices contain
two that lie in a common independent set of size `≥ a + 2 - m`. -/
theorem pair_nearMax (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) {W : Finset V} (hW : W.card = m) :
    ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      u ∈ I ∧ v ∈ I ∧ a + 2 ≤ I.card + m := by
  let e := W.equivFinOfCardEq hW
  obtain ⟨X, hX, I, h1, h2, h4⟩ := twin_tuple hn hgap h3 hI (fun i => (e.symm i : V))
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < X.card by omega)
  have := X.card_le_univ
  rw [Fintype.card_fin] at this
  exact ⟨_, (e.symm i).2, _, (e.symm j).2, fun h => hij (e.symm.injective (Subtype.ext h)),
    I, h1, h2 i hi, h2 j hj, by omega⟩

open Classical in
/-- **Dense near-maximum tuples**: if the gap is `< m`, then for some `2 ≤ r ≤ m` at least
`n^r / 2^m` of the `r`-tuples of vertices lie in an independent set of size `≥ a + 2 - r`. -/
theorem dense_nearMax_tuples (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) (hV : 0 < Fintype.card V) :
    ∃ r, 2 ≤ r ∧ r ≤ m ∧ Fintype.card V ^ r ≤
      2 ^ m * (univ.filter (fun g : Fin r → V => NearMaxTuple G a r g)).card := by
  have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hsup := palette_supersaturation (μ := fun _ : V => (Fintype.card V : ℝ)⁻¹) h3 hI
    (twin_admissible h3) (show classicalRamsey 3 (a + 2) ≤ Fintype.card V + m by omega)
    (fun _ => by positivity) (by simp [hV'.ne'])
  by_contra hcon
  push Not at hcon
  have hmass : ∀ r ∈ Icc 2 m, (m.choose r : ℝ) *
      badMass (fun _ : V => (Fintype.card V : ℝ)⁻¹) r (BadTuple G G (fun p v => G.Adj p v) a r) ≤
      m.choose r * ((2 : ℝ) ^ m)⁻¹ := by
    intro r hr
    rw [mem_Icc] at hr
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h := hcon r hr.1 hr.2
    have h' : (2 : ℝ) ^ m * (univ.filter (fun g : Fin r → V => NearMaxTuple G a r g)).card <
        (Fintype.card V : ℝ) ^ r := by exact_mod_cast h
    unfold badMass
    simp only [twin_bad_iff, prod_const, card_univ, Fintype.card_fin]
    rw [← sum_mul, sum_boole, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hsum : ∑ r ∈ Icc 2 m, (m.choose r : ℝ) < 2 ^ m := by
    have h2 : ∑ r ∈ range (m + 1), (m.choose r : ℝ) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [← h2]
    refine sum_lt_sum_of_subset (i := 0) ?_ (by simp) (by simp) (by simp) (fun _ _ _ => by positivity)
    intro r hr
    rw [mem_Icc] at hr
    exact mem_range.2 (by omega)
  have := hsup.trans (sum_le_sum hmass)
  rw [← sum_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
  linarith

/-- **Many near-maximum independent sets**: if the gap is `< m`, then for some `2 ≤ r ≤ m` the
number of independent sets of size `≥ a + 2 - r` is at least `(n/a)^r / 2^m`. -/
theorem many_nearMax (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m)
    (h3 : TriFree G) (hI : IndepBound G a) (hV : 0 < Fintype.card V) :
    ∃ r, 2 ≤ r ∧ r ≤ m ∧ Fintype.card V ^ r ≤ 2 ^ m * ((nearMax G a r).card * a ^ r) := by
  classical
  obtain ⟨r, hr2, hrm, h⟩ := dense_nearMax_tuples hn hgap h3 hI hV
  refine ⟨r, hr2, hrm, h.trans (Nat.mul_le_mul_left _ ?_)⟩
  calc _ ≤ ((nearMax G a r).biUnion (fun I => Fintype.piFinset (fun _ : Fin r => I))).card := by
        refine card_le_card (fun g hg => ?_)
        obtain ⟨I, h1, h2, h4⟩ := (mem_filter.1 hg).2
        exact mem_biUnion.2 ⟨I, mem_filter.2 ⟨mem_univ _, h1, h4⟩, Fintype.mem_piFinset.2 h2⟩
    _ ≤ _ := card_biUnion_le_card_mul _ _ _ (fun I hIm => by
        rw [Fintype.card_piFinset_const]
        exact Nat.pow_le_pow_left (hI I (mem_filter.1 hIm).2.1) _)

omit [Fintype V] in
/-- **Deficit plateau**: if `Y` (`|Y| ≥ 3`) extends to an independent set of size `≥ a+2-|Y|`
and no `Y.erase y` extends to one of size `≥ a+3-|Y|`, then each largest independent extension
`I` of `Y` has size exactly `a+2-|Y|` and is a largest extension of every `Y.erase y`. -/
theorem deficit_plateau [DecidableEq V] {Y : Finset V}
    (hdef : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ Y ⊆ I ∧ a + 2 ≤ I.card + Y.card)
    (hmin : ∀ y ∈ Y, ∀ I : Finset V, (∀ x ∈ I, ∀ z ∈ I, ¬ G.Adj x z) → Y.erase y ⊆ I →
      I.card + (Y.erase y).card < a + 2) (hY : Y.Nonempty) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ Y ⊆ I ∧ I.card + Y.card = a + 2 ∧
      ∀ y ∈ Y, ∀ J : Finset V, (∀ x ∈ J, ∀ z ∈ J, ¬ G.Adj x z) → Y.erase y ⊆ J →
        J.card ≤ I.card := by
  obtain ⟨I, h1, h2, h4⟩ := hdef
  obtain ⟨y, hy⟩ := hY
  have hc : ∀ y ∈ Y, (Y.erase y).card + 1 = Y.card := fun y hy => card_erase_add_one hy
  have h5 := hmin y hy I h1 ((erase_subset _ _).trans h2)
  have := hc y hy
  refine ⟨I, h1, h2, by omega, fun z hz J hJ hzJ => ?_⟩
  have := hmin z hz J hJ hzJ
  have := hc z hz
  omega

end Twin

end Erdos544B
