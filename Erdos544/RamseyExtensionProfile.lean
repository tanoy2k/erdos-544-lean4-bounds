import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Finite triangle-free extension calculus and consecutive Ramsey numbers `R(3,k)`

`graphRamsey` and `classicalRamsey` are copied from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`
(google-deepmind/formal-conjectures, Apache-2.0), the definitions used by `erdos_544`.
-/

namespace SimpleGraph

/-- Copied verbatim from Formal Conjectures. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- Copied verbatim from Formal Conjectures. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos544.Ext

open Finset SimpleGraph

variable {V W ι : Type*}

/-- Finite independent set. -/
def Indep (G : SimpleGraph V) (A : Finset V) : Prop := ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v

/-- Triangle-free. -/
def TF (G : SimpleGraph V) : Prop := ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w → False

/-- Every independent set has at most `a` vertices. -/
def Cap (G : SimpleGraph V) (a : ℕ) : Prop := ∀ A : Finset V, Indep G A → A.card ≤ a

/-! ## The extension calculus -/

/-- Glue `G` and `H` along a bipartite relation `B`. -/
def ext (G : SimpleGraph V) (H : SimpleGraph W) (B : V → W → Prop) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr w => B v w
    | .inr w, .inl v => B v w
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | a) h <;> exact SimpleGraph.irrefl _ h⟩

section calculus
variable (G : SimpleGraph V) (H : SimpleGraph W) (B : V → W → Prop)

@[simp] theorem ext_ll (u v : V) : (ext G H B).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl
@[simp] theorem ext_rr (x y : W) : (ext G H B).Adj (.inr x) (.inr y) ↔ H.Adj x y := Iff.rfl
@[simp] theorem ext_lr (v : V) (w : W) : (ext G H B).Adj (.inl v) (.inr w) ↔ B v w := Iff.rfl
@[simp] theorem ext_rl (v : V) (w : W) : (ext G H B).Adj (.inr w) (.inl v) ↔ B v w := Iff.rfl

/-- Exact cross-neighbourhood criterion for triangle-freeness. -/
theorem ext_tf_iff : TF (ext G H B) ↔ TF G ∧ TF H ∧
    (∀ w u v, B u w → B v w → ¬ G.Adj u v) ∧ (∀ v x y, B v x → B v y → ¬ H.Adj x y) := by
  constructor
  · intro h
    refine ⟨fun u v w a b c => h (.inl u) (.inl v) (.inl w) a b c,
      fun u v w a b c => h (.inr u) (.inr v) (.inr w) a b c,
      fun w u v a b c => h (.inl u) (.inl v) (.inr w) c b a,
      fun v x y a b c => h (.inr x) (.inr y) (.inl v) c b a⟩
  · rintro ⟨h1, h2, h3, h4⟩ (u | u) (v | v) (w | w) a b c <;>
      simp only [ext_ll, ext_rr, ext_lr, ext_rl] at a b c
    · exact h1 _ _ _ a b c
    · exact h3 _ _ _ c b a
    · exact h3 _ _ _ a b c
    · exact h4 _ _ _ a c b
    · exact h3 _ _ _ a c b
    · exact h4 _ _ _ a b c
    · exact h4 _ _ _ c b a
    · exact h2 _ _ _ a b c

/-- Independent sets of an extension split exactly. -/
theorem indep_disjSum_iff (A : Finset V) (X : Finset W) :
    Indep (ext G H B) (A.disjSum X) ↔
      Indep G A ∧ Indep H X ∧ ∀ v ∈ A, ∀ w ∈ X, ¬ B v w := by
  constructor
  · intro h
    exact ⟨fun u hu v hv => h (.inl u) (by simpa) (.inl v) (by simpa),
      fun u hu v hv => h (.inr u) (by simpa) (.inr v) (by simpa),
      fun u hu v hv => h (.inl u) (by simpa) (.inr v) (by simpa)⟩
  · rintro ⟨h1, h2, h3⟩ (u | u) hu (v | v) hv <;>
      simp only [inl_mem_disjSum, inr_mem_disjSum] at hu hv
    · exact h1 u hu v hv
    · exact h3 u hu v hv
    · exact h3 v hv u hu
    · exact h2 u hu v hv

theorem exists_disjSum (S : Finset (V ⊕ W)) :
    ∃ (A : Finset V) (X : Finset W), S = A.disjSum X :=
  ⟨S.toLeft, S.toRight, (Finset.toLeft_disjSum_toRight).symm⟩

/-- Exact capacity criterion. -/
theorem cap_ext_iff (a : ℕ) : Cap (ext G H B) a ↔
    ∀ (A : Finset V) (X : Finset W), Indep G A → Indep H X →
      (∀ v ∈ A, ∀ w ∈ X, ¬ B v w) → A.card + X.card ≤ a := by
  constructor
  · intro h A X h1 h2 h3
    have := h _ ((indep_disjSum_iff G H B A X).2 ⟨h1, h2, h3⟩)
    rwa [card_disjSum] at this
  · intro h S hS
    obtain ⟨A, X, rfl⟩ := exists_disjSum S
    obtain ⟨h1, h2, h3⟩ := (indep_disjSum_iff G H B A X).1 hS
    rw [card_disjSum]; exact h A X h1 h2 h3

end calculus

/-! ## Transport -/

theorem TF.comap {G : SimpleGraph V} (h : TF G) (f : W → V) : TF (G.comap f) :=
  fun _ _ _ a b c => h _ _ _ a b c

theorem Cap.comap {G : SimpleGraph V} {a : ℕ} (h : Cap G a) (f : W ↪ V) :
    Cap (G.comap f) a := by
  intro A hA
  rw [← card_map f]
  refine h _ ?_
  intro p hp q hq
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hp
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hq
  exact hA u hu v hv

/-! ## Bridge to `classicalRamsey` -/

theorem k3_iff (G : SimpleGraph V) : (completeGraph (Fin 3)).IsContained G ↔ ¬ TF G := by
  constructor
  · rintro ⟨f⟩ h
    have e : ∀ i j : Fin 3, i ≠ j → G.Adj (f i) (f j) := fun i j hij =>
      f.toHom.map_adj (by simpa using hij)
    exact h _ _ _ (e 0 1 (by decide)) (e 1 2 (by decide)) (e 0 2 (by decide))
  · intro h
    simp only [TF, not_forall] at h
    obtain ⟨u, v, w, a, b, c, -⟩ := h
    have key : ∀ i j : Fin 3, i ≠ j → G.Adj (![u, v, w] i) (![u, v, w] j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact a
          | exact b
          | exact c
          | exact a.symm
          | exact b.symm
          | exact c.symm
    refine ⟨⟨⟨![u, v, w], fun {i j} hij => key i j (by simpa using hij)⟩, ?_⟩⟩
    intro i j hij
    by_contra hne
    exact (key i j hne).ne hij

theorem kl_iff (G : SimpleGraph V) (l : ℕ) :
    (completeGraph (Fin l)).IsContained Gᶜ ↔ ∃ A : Finset V, Indep G A ∧ A.card = l := by
  constructor
  · rintro ⟨f⟩
    refine ⟨univ.map ⟨f, f.injective⟩, ?_, by simp⟩
    intro u hu v hv
    obtain ⟨i, -, rfl⟩ := mem_map.1 hu
    obtain ⟨j, -, rfl⟩ := mem_map.1 hv
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.irrefl _
    · have : Gᶜ.Adj (f i) (f j) := f.toHom.map_adj (by simpa using hij)
      exact ((SimpleGraph.compl_adj _ _ _).1 this).2
  · rintro ⟨A, hA, hl⟩
    let e : Fin l ≃ A := (A.equivFinOfCardEq hl).symm
    refine ⟨⟨⟨fun i => (e i : V), fun {i j} hij => ?_⟩, ?_⟩⟩
    · have hne : i ≠ j := by simpa using hij
      rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hne (e.injective (Subtype.ext h)), hA _ (e i).2 _ (e j).2⟩
    · intro i j hij
      exact e.injective (Subtype.ext hij)

theorem not_cap_iff (G : SimpleGraph V) (a : ℕ) :
    ¬ Cap G a ↔ ∃ A : Finset V, Indep G A ∧ A.card = a + 1 := by
  constructor
  · intro h
    simp only [Cap, not_forall, not_le] at h
    obtain ⟨A, hA, hc⟩ := h
    obtain ⟨A', hs, hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hc)
    exact ⟨A', fun u hu v hv => hA u (hs hu) v (hs hv), hc'⟩
  · rintro ⟨A, hA, hc⟩ h
    have := h A hA
    omega

/-- A triangle-free graph with capacity `a` has at most `(a+1)^2` vertices. -/
theorem card_le_sq {G : SimpleGraph V} (hT : TF G) (a : ℕ) :
    ∀ X : Finset V, (∀ A ⊆ X, Indep G A → A.card ≤ a) → X.card ≤ (a + 1) ^ 2 := by
  classical
  induction a with
  | zero =>
    intro X h
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · have := h {v} (by simpa using hv) (by intro u hu w hw; simp_all)
      simp at this
  | succ a ih =>
    intro X h
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    have h1 : (X.filter (G.Adj v)).card ≤ a + 1 := h _ (filter_subset _ _) (by
      intro x hx y hy hxy
      exact hT v x y (mem_filter.1 hx).2 hxy (mem_filter.1 hy).2)
    have h2 : ((X.filter (¬ G.Adj v ·)).erase v).card ≤ (a + 1) ^ 2 := by
      apply ih
      intro A hA hi
      have hvA : v ∉ A := fun hh => by simpa using hA hh
      have := h (insert v A) (by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hv
        · exact (mem_filter.1 (mem_of_mem_erase (hA hx))).1) (by
        have hn : ∀ x ∈ A, ¬ G.Adj v x := fun x hx =>
          (mem_filter.1 (mem_of_mem_erase (hA hx))).2
        intro x hx y hy
        rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
        · rw [hx, hy]; exact SimpleGraph.irrefl _
        · rw [hx]; exact hn y hy
        · rw [hy]; exact fun q => hn x hx q.symm
        · exact hi x hx y hy)
      rw [card_insert_of_notMem hvA] at this
      omega
    have h3 := card_filter_add_card_filter_not (s := X) (G.Adj v)
    have h4 := pred_card_le_card_erase (s := X.filter (¬ G.Adj v ·)) (a := v)
    have h5 : (a + 1 + 1) ^ 2 = (a + 1) ^ 2 + 2 * a + 3 := by ring
    omega

/-- `R(3,a+1)`, in the notation of Formal Conjectures. -/
theorem ramsey_set (a : ℕ) : classicalRamsey 3 (a + 1) =
    sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), TF C → ¬ Cap C a} := by
  unfold classicalRamsey graphRamsey
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, k3_iff, kl_iff, not_cap_iff]
  exact forall_congr' fun C => by tauto

theorem ramsey_mem (a : ℕ) :
    ∀ C : SimpleGraph (Fin (classicalRamsey 3 (a + 1))), TF C → ¬ Cap C a := by
  have hne : {n : ℕ | ∀ C : SimpleGraph (Fin n), TF C → ¬ Cap C a}.Nonempty := by
    refine ⟨(a + 1) ^ 2 + 1, fun C hT hC => ?_⟩
    have := card_le_sq hT a univ (fun A _ hA => hC A hA)
    simp at this
  have := Nat.sInf_mem hne
  rw [ramsey_set]
  exact this

/-- Lower-bound certificate: any finite `(3,a+1)`-graph has fewer than `R(3,a+1)` vertices. -/
theorem card_lt_ramsey [Fintype V] {G : SimpleGraph V} {a : ℕ} (hT : TF G) (hC : Cap G a) :
    Fintype.card V < classicalRamsey 3 (a + 1) := by
  by_contra h
  push Not at h
  obtain ⟨f⟩ : Nonempty (Fin (classicalRamsey 3 (a + 1)) ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ramsey_mem a _ (hT.comap f) (hC.comap f)

/-- Critical graphs exist: a `(3,a+1)`-graph on `R(3,a+1)-1` vertices. -/
theorem exists_critical (a : ℕ) : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    TF G ∧ Cap G a ∧ n + 1 = classicalRamsey 3 (a + 1) := by
  have h0 : 0 < classicalRamsey 3 (a + 1) := by
    have := card_lt_ramsey (V := Fin 0) (G := ⊥) (a := a)
      (fun u => u.elim0) (fun A _ => by simp [Finset.eq_empty_of_isEmpty A])
    simpa using this
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = classicalRamsey 3 (a + 1) := ⟨_, Nat.succ_pred_eq_of_pos h0⟩
  have hlt : n < sInf {n : ℕ | ∀ C : SimpleGraph (Fin n), TF C → ¬ Cap C a} := by
    rw [← ramsey_set]; omega
  have := Nat.notMem_of_lt_sInf hlt
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at this
  obtain ⟨G, h1, h2⟩ := this
  exact ⟨n, G, h1, h2, hn⟩

/-! ## Threshold certificate and dual obstruction -/

/-- An `m`-vertex extension of a critical graph with capacity `a+t` gives a gap `≥ m`. -/
theorem threshold_increment [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {B : V → W → Prop} {a t : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hT : TF (ext G H B)) (hC : Cap (ext G H B) (a + t)) :
    classicalRamsey 3 (a + 1) + Fintype.card W ≤ classicalRamsey 3 (a + t + 1) := by
  have := card_lt_ramsey hT hC
  rw [Fintype.card_sum] at this
  omega

/-- If the gap is smaller than `|W|`, every admissible extension of every critical graph is
blocked by independent `A`, `X` without cross edges, with `|X| ≥ 2` and `|A|+|X| ≥ a+2`. -/
theorem small_gap_obstruction [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {B : V → W → Prop} {a : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1)) (hG : Cap G a)
    (hT : TF (ext G H B))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + Fintype.card W) :
    ∃ (A : Finset V) (X : Finset W), Indep G A ∧ Indep H X ∧
      (∀ v ∈ A, ∀ w ∈ X, ¬ B v w) ∧ a + 2 ≤ A.card + X.card ∧ 2 ≤ X.card := by
  by_contra hcon
  have hC : Cap (ext G H B) (a + 1) := by
    rw [cap_ext_iff]
    intro A X h1 h2 h3
    by_contra hlt
    exact hcon ⟨A, X, h1, h2, h3, by omega, by have := hG A h1; omega⟩
  have := threshold_increment hn hT hC
  rw [show a + 1 + 1 = a + 2 from rfl] at this
  omega

/-! ## The trace-gadget theorem -/

/-- **Trace-gadget theorem.** Delete the vertices `u i` of `G`, insert a graph `Q`, and join a
surviving vertex `v` with trace `τ i = [u i ~ v]` to all `x` with `att τ x`.
`P` holds for all traces that occur, `R` for all traces of adjacent surviving pairs. -/
theorem trace_gadget [Fintype V] [Fintype W] [Fintype ι] {G : SimpleGraph V} {a t : ℕ}
    (hG : TF G) (hC : Cap G a) (u : ι ↪ V) (Q : SimpleGraph W)
    (att : (ι → Bool) → W → Bool) (P : (ι → Bool) → Prop) (R : (ι → Bool) → (ι → Bool) → Prop)
    (hP : ∀ (v : V) (τ : ι → Bool), v ∉ Set.range u → (∀ i, τ i = true ↔ G.Adj (u i) v) → P τ)
    (hR : ∀ (v v' : V) (τ τ' : ι → Bool), v ∉ Set.range u → v' ∉ Set.range u → G.Adj v v' →
      (∀ i, τ i = true ↔ G.Adj (u i) v) → (∀ i, τ' i = true ↔ G.Adj (u i) v') → R τ τ')
    (hQ : TF Q)
    (h1 : ∀ τ τ', P τ → P τ' → R τ τ' → ∀ x, att τ x = true → att τ' x = true → False)
    (h2 : ∀ τ, P τ → ∀ x y, Q.Adj x y → att τ x = true → att τ y = true → False)
    (hcap : ∀ J : Finset W, Indep Q J → ∃ S : Finset ι,
      (∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj (u i) (u j)) ∧ J.card ≤ S.card + t ∧
      ∀ τ, P τ → (∀ x ∈ J, att τ x = false) → ∀ i ∈ S, τ i = false) :
    Fintype.card V + Fintype.card W <
      classicalRamsey 3 (a + t + 1) + Fintype.card ι := by
  classical
  let O := {v : V // v ∉ Set.range u}
  let tr : V → ι → Bool := fun v i => decide (G.Adj (u i) v)
  have htr : ∀ v i, tr v i = true ↔ G.Adj (u i) v := fun v i => by simp [tr]
  let B : O → W → Prop := fun v x => att (tr v) x = true
  have hT : TF (ext (G.comap (Subtype.val : O → V)) Q B) := by
    rw [ext_tf_iff]
    refine ⟨hG.comap _, hQ, ?_, ?_⟩
    · intro w v v' hv hv' h
      exact h1 _ _ (hP _ _ v.2 (htr v)) (hP _ _ v'.2 (htr v'))
        (hR _ _ _ _ v.2 v'.2 h (htr v) (htr v')) w hv hv'
    · intro v x y hx hy h
      exact h2 _ (hP _ _ v.2 (htr v)) x y h hx hy
  have hK : Cap (ext (G.comap (Subtype.val : O → V)) Q B) (a + t) := by
    rw [cap_ext_iff]
    intro A J hA hJ hB
    obtain ⟨S, hS2, hS3, hS1⟩ := hcap J hJ
    have hdis : Disjoint (A.map ⟨Subtype.val, Subtype.val_injective⟩) (S.map u) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨v, -, rfl⟩ := mem_map.1 hx
      obtain ⟨i, -, hi⟩ := mem_map.1 hx'
      exact v.2 ⟨i, hi⟩
    have hcross : ∀ v ∈ A, ∀ i ∈ S, ¬ G.Adj (u i) v := by
      intro v hv i hi h
      have := hS1 (tr v) (hP _ _ v.2 (htr v))
        (fun x hx => Bool.eq_false_iff.2 (hB v hv x hx)) i hi
      rw [(htr v i).2 h] at this
      exact Bool.noConfusion this
    have := hC (A.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ S.map u) (by
      intro x hx y hy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy <;>
        obtain ⟨p, hp, rfl⟩ := mem_map.1 hx <;> obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
      · exact hA p hp q hq
      · exact fun h => hcross p hp q hq h.symm
      · exact hcross q hq p hp
      · exact hS2 p hp q hq)
    rw [card_union_of_disjoint hdis, card_map, card_map] at this
    omega
  have h : Fintype.card O + Fintype.card W < classicalRamsey 3 (a + t + 1) := by
    rw [← Fintype.card_sum]; exact card_lt_ramsey hT hK
  have hO : Fintype.card O + Fintype.card ι = Fintype.card V := by
    have e : V ≃ O ⊕ ι := (Equiv.sumCompl (fun v : V => v ∉ Set.range u)).symm.trans
      (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.subtypeEquivRight (fun v => not_not)).trans
          (Equiv.ofInjective u u.injective).symm))
    rw [Fintype.card_congr e, Fintype.card_sum]
  omega

/-- Build a graph on `Fin n` from an edge list. -/
def ofEdges {n : ℕ} (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (E : List (Fin n × Fin n)) : DecidableRel (ofEdges E).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)))

/-! ## The classical gap `≥ 3` -/

def pathQ : SimpleGraph (Fin 4) := ofEdges [(0, 2), (1, 3), (2, 3)]

theorem gap_three (a : ℕ) (ha : 1 ≤ a) :
    classicalRamsey 3 (a + 1) + 3 ≤ classicalRamsey 3 (a + 2) := by
  obtain ⟨n, G, hT, hC, hn⟩ := exists_critical a
  have h1 : 1 < classicalRamsey 3 (a + 1) := by
    have := card_lt_ramsey (V := Fin 1) (G := ⊥) (a := a) (fun u v w h => h.elim)
      (fun A _ => (card_le_univ A).trans (by simpa using ha))
    simpa using this
  have hpos : 0 < n := by omega
  let u : Fin 1 ↪ Fin n := ⟨fun _ => ⟨0, hpos⟩, fun i j _ => Subsingleton.elim i j⟩
  have := trace_gadget (t := 1) hT hC u pathQ
    (fun τ x => τ 0 && decide (x.val < 2)) (fun _ => True)
    (fun τ τ' => ¬ (τ 0 = true ∧ τ' 0 = true)) (fun _ _ _ _ => trivial)
    (fun v v' τ τ' _ _ h ht ht' hh => hT _ _ _ ((ht 0).1 hh.1) h ((ht' 0).1 hh.2))
    (by unfold TF pathQ; decide)
    (by
      intro τ τ' _ _ h x hx hy
      simp only [Bool.and_eq_true] at hx hy
      exact h ⟨hx.1, hy.1⟩)
    (by
      intro τ _ x y hxy hx hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy
      have key : ∀ x y : Fin 4, pathQ.Adj x y → x.val < 2 → y.val < 2 → False := by
        unfold pathQ; decide
      exact key x y hxy hx.2 hy.2) (by
      intro J hJ
      have key : ∀ J : Finset (Fin 4), (∀ x ∈ J, ∀ y ∈ J, ¬ pathQ.Adj x y) →
          J.card ≤ 1 ∨ (J.card ≤ 2 ∧ (0 ∈ J ∨ 1 ∈ J)) := by unfold pathQ; decide +kernel
      rcases key J hJ with h | ⟨h, h'⟩
      · exact ⟨∅, by simp, by simpa using h, by simp⟩
      · refine ⟨{0}, ?_, by simpa using h, ?_⟩
        · intro i _ j _; rw [Subsingleton.elim i j]; exact SimpleGraph.irrefl _
        · intro τ _ hτ i _
          rw [Subsingleton.elim i 0]
          rcases h' with h' | h' <;> simpa using hτ _ h')
  simp only [Fintype.card_fin] at this
  rw [show a + 1 + 1 = a + 2 from rfl] at this
  omega

theorem ramsey_ge (a : ℕ) (ha : 1 ≤ a) : 3 * a ≤ classicalRamsey 3 (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have := card_lt_ramsey (V := Fin 2) (G := ⊤) (a := 1) (by unfold TF; decide)
      (by unfold Cap Indep; decide)
    simp only [Fintype.card_fin] at this
    omega
  | succ a ha ih =>
    have := gap_three a ha
    rw [show a + 1 + 1 = a + 2 from rfl]
    omega

/-! ## Gap `≥ 4`, case 1: the host contains a 4-cycle -/

def wagnerQ : SimpleGraph (Fin 8) := ofEdges
  [(0, 1), (0, 2), (0, 3), (1, 6), (1, 7), (2, 4), (2, 5), (3, 4), (3, 7), (4, 6), (5, 6), (5, 7)]

def cycAtt (τ : Fin 4 → Bool) (x : Fin 8) : Bool :=
  if τ 0 && τ 2 then x ∈ [1, 4, 5] else if τ 1 && τ 3 then x ∈ [2, 6, 7]
  else if τ 0 then x ∈ [1, 4] else if τ 1 then x ∈ [0, 6]
  else if τ 2 then x ∈ [3, 5] else if τ 3 then x ∈ [2, 7] else false

def cycP (τ : Fin 4 → Bool) : Prop :=
  ¬ (τ 0 = true ∧ τ 1 = true) ∧ ¬ (τ 1 = true ∧ τ 2 = true) ∧
  ¬ (τ 2 = true ∧ τ 3 = true) ∧ ¬ (τ 0 = true ∧ τ 3 = true)

instance : DecidablePred cycP := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem wagner_cap : ∀ J : Finset (Fin 8), (∀ x ∈ J, ∀ y ∈ J, ¬ wagnerQ.Adj x y) →
    ∃ S ∈ [∅, {0}, {1}, {2}, {3}, {0, 2}, ({1, 3} : Finset (Fin 4))], J.card ≤ S.card + 1 ∧
      ∀ τ, cycP τ → (∀ x ∈ J, cycAtt τ x = false) → ∀ i ∈ S, τ i = false := by
  unfold wagnerQ; decide +kernel

theorem gap_of_cycle4 {n a : ℕ} {G : SimpleGraph (Fin n)} (hT : TF G) (hC : Cap G a)
    {p q r s : Fin n} (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hps : G.Adj p s)
    (hpr : p ≠ r) (hqs : q ≠ s) : n + 5 ≤ classicalRamsey 3 (a + 2) := by
  have npr : ¬ G.Adj p r := fun h => hT _ _ _ hpq hqr h
  have nqs : ¬ G.Adj q s := fun h => hT _ _ _ hqr hrs h
  have inj : Function.Injective ![p, q, r, s] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
        | exact absurd hij hpq.ne | exact absurd hij hpq.ne' | exact absurd hij hqr.ne
        | exact absurd hij hqr.ne' | exact absurd hij hrs.ne | exact absurd hij hrs.ne'
        | exact absurd hij hps.ne | exact absurd hij hps.ne' | exact absurd hij hpr
        | exact absurd hij hpr.symm | exact absurd hij hqs | exact absurd hij hqs.symm
  have := trace_gadget (t := 1) hT hC ⟨![p, q, r, s], inj⟩ wagnerQ cycAtt cycP
    (fun τ τ' => ∀ i, ¬ (τ i = true ∧ τ' i = true))
    (by
      intro v τ _ h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp at h0 h1 h2 h3
      unfold cycP
      rw [h0, h1, h2, h3]
      exact ⟨fun h => hT _ _ _ hpq h.2 h.1, fun h => hT _ _ _ hqr h.2 h.1,
        fun h => hT _ _ _ hrs h.2 h.1, fun h => hT _ _ _ hps h.2 h.1⟩)
    (fun v v' τ τ' _ _ h ht ht' i hh => hT _ _ _ ((ht i).1 hh.1) h ((ht' i).1 hh.2))
    (by unfold TF wagnerQ; decide +kernel) (by decide +kernel)
    (by unfold wagnerQ; decide +kernel) (by
      intro J hJ
      obtain ⟨S, hS, h1, h2⟩ := wagner_cap J hJ
      refine ⟨S, ?_, h1, h2⟩
      have hS' : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨ S = {0, 2} ∨ S = {1, 3} := by
        simpa using hS
      rcases hS' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro i hi j hj <;>
        simp at hi hj
      all_goals first
        | (subst hi; subst hj; exact SimpleGraph.irrefl _)
        | (rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
            first
              | exact SimpleGraph.irrefl _
              | exact npr
              | exact nqs
              | exact fun h => npr h.symm
              | exact fun h => nqs h.symm))
  simp only [Fintype.card_fin] at this
  rw [show a + 1 + 1 = a + 2 from rfl] at this
  omega

/-! ## Gap `≥ 4`, case 2: no 4-cycle, but a vertex of degree at least three -/

def clawQ : SimpleGraph (Fin 8) := ofEdges
  [(0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (5, 6), (5, 7)]

def clawAtt (τ : Fin 4 → Bool) (x : Fin 8) : Bool :=
  if τ 0 then x ∈ [0, 2, 6, 7] else if τ 1 then x ∈ [1, 6]
  else if τ 2 then x ∈ [4, 7] else if τ 3 then x ∈ [0, 5] else false

def clawP (τ : Fin 4 → Bool) : Prop := ∀ i j, τ i = true → τ j = true → i = j

def clawR (τ τ' : Fin 4 → Bool) : Prop :=
  ∀ i j, τ i = true → τ' j = true → i ≠ j ∧ i ≠ 0 ∧ j ≠ 0

instance : DecidablePred clawP := fun τ =>
  inferInstanceAs (Decidable (∀ i j, τ i = true → τ j = true → i = j))
instance : DecidableRel clawR := fun τ τ' =>
  inferInstanceAs (Decidable (∀ i j, τ i = true → τ' j = true → i ≠ j ∧ i ≠ 0 ∧ j ≠ 0))

theorem claw_cap : ∀ J : Finset (Fin 8), (∀ x ∈ J, ∀ y ∈ J, ¬ clawQ.Adj x y) →
    ∃ S ∈ [∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, ({1, 2, 3} : Finset (Fin 4))],
      J.card ≤ S.card + 1 ∧
      ∀ τ, clawP τ → (∀ x ∈ J, clawAtt τ x = false) → ∀ i ∈ S, τ i = false := by
  unfold clawQ; decide +kernel

/-- No 4-cycle: distinct vertices have at most one common neighbour. -/
def C4Free (G : SimpleGraph V) : Prop :=
  ∀ p q r s, G.Adj p q → G.Adj q r → G.Adj r s → G.Adj p s → p ≠ r → q ≠ s → False

theorem gap_of_claw {n a : ℕ} {G : SimpleGraph (Fin n)} (hT : TF G) (hC : Cap G a)
    (h4 : C4Free G) {c x y z : Fin n} (hx : G.Adj c x) (hy : G.Adj c y) (hz : G.Adj c z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : n + 5 ≤ classicalRamsey 3 (a + 2) := by
  let f : Fin 4 → Fin n := ![c, x, y, z]
  have leaf : ∀ i, i ≠ 0 → G.Adj c (f i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact hx
    · exact hy
    · exact hz
  have inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
        | exact absurd hij hx.ne | exact absurd hij hx.ne' | exact absurd hij hy.ne
        | exact absurd hij hy.ne' | exact absurd hij hz.ne | exact absurd hij hz.ne'
        | exact absurd hij hxy | exact absurd hij hxy.symm | exact absurd hij hxz
        | exact absurd hij hxz.symm | exact absurd hij hyz | exact absurd hij hyz.symm
  have ind : ∀ i j, i ≠ 0 → j ≠ 0 → ¬ G.Adj (f i) (f j) := fun i j hi hj h =>
    hT _ _ _ (leaf i hi) h (leaf j hj)
  have := trace_gadget (t := 1) hT hC ⟨f, inj⟩ clawQ clawAtt clawP clawR
    (by
      intro v τ hv h i j hi hj
      have hi := (h i).1 hi
      have hj := (h j).1 hj
      change G.Adj (f i) v at hi
      change G.Adj (f j) v at hj
      by_contra hne
      by_cases i0 : i = 0
      · subst i0
        exact hT _ _ _ (leaf j (Ne.symm hne)) hj hi
      · by_cases j0 : j = 0
        · subst j0
          exact hT _ _ _ (leaf i hne) hi hj
        · exact h4 _ _ _ _ (leaf i i0) hi hj.symm (leaf j j0)
            (fun h => hv ⟨0, h⟩) (fun h => hne (inj h)))
    (by
      intro v v' τ τ' hv hv' hvv h h' i j hi hj
      have hi := (h i).1 hi
      have hj := (h' j).1 hj
      change G.Adj (f i) v at hi
      change G.Adj (f j) v' at hj
      have hne : i ≠ j := by
        rintro rfl
        exact hT _ _ _ hi hvv hj
      refine ⟨hne, ?_, ?_⟩
      · rintro rfl
        exact h4 _ _ _ _ hi hvv hj.symm (leaf j hne.symm)
          (fun h => hv' ⟨0, h⟩) (fun h => hv ⟨j, h.symm⟩)
      · rintro rfl
        exact h4 _ _ _ _ hj hvv.symm hi.symm (leaf i hne)
          (fun h => hv ⟨0, h⟩) (fun h => hv' ⟨i, h.symm⟩))
    (by unfold TF clawQ; decide +kernel) (by decide +kernel)
    (by unfold clawQ; decide +kernel) (by
      intro J hJ
      obtain ⟨S, hS, h1, h2⟩ := claw_cap J hJ
      refine ⟨S, ?_, h1, h2⟩
      have key : ∀ S ∈ [∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3},
          ({1, 2, 3} : Finset (Fin 4))], S = {0} ∨ (0 : Fin 4) ∉ S := by decide
      have hS' := key S hS
      rcases hS' with rfl | h0
      · intro i hi j hj
        rw [mem_singleton.1 hi, mem_singleton.1 hj]; exact SimpleGraph.irrefl _
      · intro i hi j hj
        exact ind i j (fun h => h0 (h ▸ hi)) (fun h => h0 (h ▸ hj)))
  simp only [Fintype.card_fin] at this
  rw [show a + 1 + 1 = a + 2 from rfl] at this
  omega

/-! ## Gap `≥ 4`, case 3: maximum degree at most two is impossible -/

theorem indep_union {G : SimpleGraph V} [DecidableEq V] {A B : Finset V} (hA : Indep G A)
    (hB : Indep G B) (h : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : Indep G (A ∪ B) := by
  intro x hx y hy
  rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
  · exact hA x hx y hy
  · exact h x hx y hy
  · exact fun q => h y hy x hx q.symm
  · exact hB x hx y hy

theorem deg_two_bound {G : SimpleGraph V} (hT : TF G)
    (hD : ∀ (v : V) (D : Finset V), (∀ x ∈ D, G.Adj v x) → D.card ≤ 2) :
    ∀ (m : ℕ) (X : Finset V), X.card ≤ m → ∃ A ⊆ X, Indep G A ∧ 2 * X.card ≤ 5 * A.card := by
  classical
  intro m
  induction m with
  | zero => exact fun X h => ⟨∅, by simp, by simp [Indep], by omega⟩
  | succ m ih =>
    intro X hX
    -- peeling: remove `D ⊇ I ∪ N(I)`, keep the independent set `I`
    have peel : ∀ I D : Finset V, I ⊆ X → I ⊆ D → Indep G I → I.Nonempty →
        (∀ x ∈ I, ∀ y ∈ X, G.Adj x y → y ∈ D) → 2 * D.card ≤ 5 * I.card →
        ∃ A ⊆ X, Indep G A ∧ 2 * X.card ≤ 5 * A.card := by
      intro I D hIX hID hI hne hN hc
      obtain ⟨i, hi⟩ := hne
      have hlt : (X \ D).card < X.card :=
        card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h (hIX hi))).2 (hID hi)⟩
      obtain ⟨A, hAX, hA, hAc⟩ := ih (X \ D) (by omega)
      have hd : Disjoint I A := by
        rw [Finset.disjoint_left]
        exact fun x hx hx' => (mem_sdiff.1 (hAX hx')).2 (hID hx)
      refine ⟨I ∪ A, union_subset hIX (hAX.trans sdiff_subset),
        indep_union hI hA fun x hx y hy h => ?_, ?_⟩
      · exact (mem_sdiff.1 (hAX hy)).2 (hN x hx y (mem_sdiff.1 (hAX hy)).1 h)
      · rw [card_union_of_disjoint hd]
        have := le_card_sdiff D X
        omega
    have single : ∀ v ∈ X, (X.filter (G.Adj v)).card ≤ 1 →
        ∃ A ⊆ X, Indep G A ∧ 2 * X.card ≤ 5 * A.card := by
      intro v hv h
      refine peel {v} (insert v (X.filter (G.Adj v))) (by simpa using hv) (by simp) ?_
        (by simp) ?_ ?_
      · intro x hx y hy
        rw [mem_singleton.1 hx, mem_singleton.1 hy]; exact SimpleGraph.irrefl _
      · intro x hx y hy hxy
        rw [mem_singleton.1 hx] at hxy
        exact mem_insert_of_mem (mem_filter.2 ⟨hy, hxy⟩)
      · have := card_insert_le v (X.filter (G.Adj v))
        rw [card_singleton]; omega
    rcases X.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, by simp, by simp [Indep], by simp⟩
    by_cases hv1 : (X.filter (G.Adj v)).card ≤ 1
    · exact single v hv hv1
    obtain ⟨x, hx⟩ : (X.filter (G.Adj v)).Nonempty := card_pos.1 (by omega)
    obtain ⟨hxX, hvx⟩ := mem_filter.1 hx
    by_cases hx1 : (X.filter (G.Adj x)).card ≤ 1
    · exact single x hxX hx1
    obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < (X.filter (G.Adj x)).card) v
    obtain ⟨hwX, hxw⟩ := mem_filter.1 hw
    have hvw : ¬ G.Adj v w := fun h => hT _ _ _ hvx hxw h
    have c1 : (X.filter (G.Adj v)).card ≤ 2 := hD v _ fun y hy => (mem_filter.1 hy).2
    have c2 : (X.filter (G.Adj w)).card ≤ 2 := hD w _ fun y hy => (mem_filter.1 hy).2
    have c3 : ((X.filter (G.Adj w)).erase x).card ≤ 1 := by
      rw [card_erase_of_mem (mem_filter.2 ⟨hxX, hxw.symm⟩)]; omega
    refine peel {v, w}
      (insert v (insert w (X.filter (G.Adj v) ∪ (X.filter (G.Adj w)).erase x))) ?_ ?_ ?_
      (by simp) ?_ ?_
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hv
      · rw [mem_singleton.1 hy]; exact hwX
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · simp
      · rw [mem_singleton.1 hy]; simp
    · intro p hp q hq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq]
      · exact SimpleGraph.irrefl _
      · exact hvw
      · exact fun h => hvw h.symm
      · exact SimpleGraph.irrefl _
    · intro p hp y hy hpy
      simp only [mem_insert, mem_singleton] at hp
      simp only [mem_insert, mem_union, mem_filter, mem_erase]
      rcases hp with hp | hp <;> rw [hp] at hpy
      · exact .inr (.inr (.inl ⟨hy, hpy⟩))
      · by_cases hyx : y = x
        · rw [hyx]; exact .inr (.inr (.inl ⟨hxX, hvx⟩))
        · exact .inr (.inr (.inr ⟨hyx, hy, hpy⟩))
    · have e1 := card_insert_le v (insert w (X.filter (G.Adj v) ∪ (X.filter (G.Adj w)).erase x))
      have e2 := card_insert_le w (X.filter (G.Adj v) ∪ (X.filter (G.Adj w)).erase x)
      have e3 := card_union_le (X.filter (G.Adj v)) ((X.filter (G.Adj w)).erase x)
      rw [card_pair hwv.symm]
      omega

/-! ## The main theorem -/

/-- **Gap at least four.** `R(3,k+1) ≥ R(3,k) + 4` for every `k ≥ 4`. -/
theorem gap_four (k : ℕ) (hk : 4 ≤ k) :
    classicalRamsey 3 k + 4 ≤ classicalRamsey 3 (k + 1) := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, G, hT, hC, hn⟩ := exists_critical a
  rw [← hn, show a + 1 + 1 = a + 2 from rfl]
  suffices h : n + 5 ≤ classicalRamsey 3 (a + 2) by omega
  by_cases h4 : C4Free G
  · by_cases hD : ∀ (v : Fin n) (D : Finset (Fin n)), (∀ x ∈ D, G.Adj v x) → D.card ≤ 2
    · exfalso
      obtain ⟨A, -, hA, hc⟩ := deg_two_bound hT hD _ univ le_rfl
      have h1 := hC A hA
      have h2 := ramsey_ge a (by omega)
      rw [card_univ, Fintype.card_fin] at hc
      omega
    · push Not at hD
      obtain ⟨v, D, hD, hc⟩ := hD
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hc
      exact gap_of_claw hT hC h4 (hD x hx) (hD y hy) (hD z hz) hxy hxz hyz
  · simp only [C4Free, not_forall] at h4
    obtain ⟨p, q, r, s, h1, h2, h3, h5, h6, h7, -⟩ := h4
    exact gap_of_cycle4 hT hC h1 h2 h3 h5 h6 h7

/-- The same in the integer-difference form used by `erdos_544`. -/
theorem gap_four_int (k : ℕ) (hk : 4 ≤ k) :
    (4 : ℤ) ≤ (classicalRamsey 3 (k + 1) : ℤ) - (classicalRamsey 3 k : ℤ) := by
  have := gap_four k hk
  omega

end Erdos544.Ext
