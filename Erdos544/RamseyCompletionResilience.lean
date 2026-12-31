import Erdos544.RamseyBlockerFrontier

/-!
# Erdős 544: deletion followed by triangle-free recompletion

`G` has order `R(3,k+1) - 1`. Delete `D`, add edges on the survivors, stay triangle-free. If no
independent `k`-set is left then `R(3,k+1) - R(3,k) ≤ |D|`.
**Neither source target is proved.** `G_SMALL_COMPLETION` and `G_GAP_ATTAINED` are open hypotheses.
-/

namespace Erdos544.Completion

open Finset SimpleGraph Filter
open Erdos544.Ext Erdos544.Cover Erdos544.Surgery Erdos544.Frontier Erdos544.Subq Erdos544.Blocker

section finite
variable {V κ : Type*}

/-! ## Completions and resilience -/

/-- `H` is triangle-free and contains all edges of `G` between vertices outside `D`. -/
def Completes (G H : SimpleGraph V) (D : Finset V) : Prop :=
  TF H ∧ ∀ x y, x ∉ D → y ∉ D → G.Adj x y → H.Adj x y

theorem Completes.indep {G H : SimpleGraph V} {D A : Finset V} (h : Completes G H D)
    (hA : Indep H A) (hd : Disjoint A D) : Indep G A := fun x hx y hy hxy =>
  hA x hx y hy (h.2 x y (Finset.disjoint_left.1 hd hx) (Finset.disjoint_left.1 hd hy) hxy)

/-- **Completion resilience**, with a further deletion `T` made after the completion is fixed. -/
theorem completion_resilient [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {D : Finset V}
    (h : Completes G H D) {b : ℕ} (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2))
    (T : Finset V) (hT : classicalRamsey 3 (b + 1) + (D ∪ T).card < classicalRamsey 3 (b + 2)) :
    ∃ A, Indep H A ∧ Indep G A ∧ A.card = b + 1 ∧ Disjoint A (D ∪ T) := by
  obtain ⟨A, h1, h2, h3⟩ := resilient_of_critical (g := (D ∪ T).card + 1) h.1 hn (by omega) (D ∪ T)
    (by omega)
  exact ⟨A, h1, h.indep h1 (h3.mono_right subset_union_left), h2, h3⟩

/-- **Fewer host edges is easier.** A completion of `G'` is a completion of every subgraph, so
certificates may be sought on edge-minimal critical hosts. -/
theorem Completes.anti {G G' H : SimpleGraph V} {D : Finset V} (hle : G ≤ G')
    (h : Completes G' H D) : Completes G H D := ⟨h.1, fun x y hx hy hxy => h.2 x y hx hy (hle hxy)⟩

/-- **Saturated hosts.** If every non-adjacent pair of `G` has a common neighbour, a completion can
destroy a set `A` disjoint from `D` only if some deleted vertex has two neighbours in `A`. -/
theorem saturated_two_neighbours [DecidableEq V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    {D A : Finset V} (hsat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y)
    (h : Completes G H D) (hA : Indep G A) (hd : Disjoint A D) (hno : ¬ Indep H A) :
    ∃ z ∈ D, 2 ≤ (A.filter (G.Adj z)).card := by
  simp only [Indep, not_forall, not_not] at hno
  obtain ⟨x, hx, y, hy, hxy⟩ := hno
  obtain ⟨z, hzx, hzy⟩ := hsat x y hxy.ne (hA x hx y hy)
  have hxD := Finset.disjoint_left.1 hd hx
  have hyD := Finset.disjoint_left.1 hd hy
  refine ⟨z, ?_, ?_⟩
  · by_contra hz
    exact h.1 x z y (h.2 x z hxD hz hzx.symm) (h.2 z y hz hyD hzy) hxy
  · rw [← card_pair hxy.ne]
    refine card_le_card fun u hu => ?_
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_filter.2 ⟨hx, hzx⟩
    · rw [mem_singleton.1 hu]
      exact mem_filter.2 ⟨hy, hzy⟩

/-! ## Jointly safe insertions along a proper colouring -/

/-- Delete the edges at `D`, insert `F`. -/
def ins (G F : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := (x ∉ D ∧ y ∉ D ∧ G.Adj x y) ∨ F.Adj x y
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) fun h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => SimpleGraph.irrefl _ h.2.2) (SimpleGraph.irrefl _)⟩

/-- Eligible pairs: surviving, of equal colour, with all common `G`-neighbours in `D`. -/
def elig (G : SimpleGraph V) (p : V → κ) (D : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∉ D ∧ y ∉ D ∧ p x = p y ∧ ∀ z, G.Adj x z → G.Adj y z → z ∈ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1.symm, fun z a b => h.2.2.2.2 z b a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Joint safety.** For a proper colouring `p` of `G`, *every* triangle-free set of eligible pairs
can be inserted simultaneously. One independent pool is the case of one non-trivial colour class;
matchings need no special treatment. -/
theorem ins_tf {G F : SimpleGraph V} {p : V → κ} {D : Finset V} (hG : TF G)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) (hF : F ≤ elig G p D) (hT : TF F) : TF (ins G F D) := by
  rintro x y z (⟨h1, h2, a⟩ | a) (⟨h3, h4, b⟩ | b) (⟨h5, h6, c⟩ | c)
  · exact hG x y z a b c
  · exact h2 ((hF c).2.2.2.2 y a b.symm)
  · exact h1 ((hF b).2.2.2.2 x a.symm c.symm)
  · exact hp x y a ((hF c).2.2.2.1.trans (hF b).2.2.2.1.symm)
  · exact h4 ((hF a).2.2.2.2 z c b)
  · exact hp y z b ((hF a).2.2.2.1.symm.trans (hF c).2.2.2.1)
  · exact hp x z c ((hF a).2.2.2.1.trans (hF b).2.2.2.1)
  · exact hT x y z a b c

theorem ins_completes {G F : SimpleGraph V} {p : V → κ} {D : Finset V} (hG : TF G)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) (hF : F ≤ elig G p D) (hT : TF F) :
    Completes G (ins G F D) D :=
  ⟨ins_tf hG hp hF hT, fun _ _ hx hy h => .inl ⟨hx, hy, h⟩⟩

/-- The edges of `E` crossing a two-colouring. -/
def cut (E : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := E.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem cut_tf (E : SimpleGraph V) (c : V → Bool) : TF (cut E c) := by
  rintro x y z ⟨-, a⟩ ⟨-, b⟩ ⟨-, d⟩
  revert a b d
  cases c x <;> cases c y <;> cases c z <;> simp

/-- **Full-cut survivor.** Below the gap, for every proper colouring `p` and every cut `c`, one
maximum independent set avoids `D ∪ T` and has no eligible pair crossing `c`. -/
theorem cut_survivor [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : V → κ} (hG : TF G)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) {b : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2)) (D T : Finset V)
    (hT : classicalRamsey 3 (b + 1) + (D ∪ T).card < classicalRamsey 3 (b + 2)) (c : V → Bool) :
    ∃ A, Indep G A ∧ A.card = b + 1 ∧ Disjoint A (D ∪ T) ∧
      ∀ x ∈ A, ∀ y ∈ A, (elig G p D).Adj x y → c x = c y := by
  obtain ⟨A, h1, h2, h3, h4⟩ := completion_resilient
    (ins_completes hG hp (F := cut (elig G p D) c) (fun _ _ h => h.1) (cut_tf _ _)) hn T hT
  refine ⟨A, h2, h3, h4, fun x hx y hy h => ?_⟩
  by_contra hne
  exact h1 x hx y hy (.inr ⟨h, hne⟩)

/-! ## Exact selectors -/

/-- A completion destroying all independent `a`-sets outside `D` is the same as an edge set that
stays triangle-free with the survivors and meets each *original* such set. -/
theorem completion_iff_selector (G : SimpleGraph V) (D : Finset V) (a : ℕ) :
    (∃ H, Completes G H D ∧ ∀ A, Indep H A → A.card = a → ¬ Disjoint A D) ↔
      ∃ F, TF (ins G F D) ∧ ∀ A, Indep G A → A.card = a → Disjoint A D →
        ∃ x ∈ A, ∃ y ∈ A, F.Adj x y := by
  constructor
  · rintro ⟨H, h, hno⟩
    refine ⟨H, fun x y z a b c => ?_, fun A hA hc hd => ?_⟩
    · have key : ∀ x y, (ins G H D).Adj x y → H.Adj x y := fun x y h' =>
        h'.elim (fun h' => h.2 x y h'.1 h'.2.1 h'.2.2) id
      exact h.1 x y z (key _ _ a) (key _ _ b) (key _ _ c)
    · by_contra hcon
      push Not at hcon
      exact hno A hcon hc hd
  · rintro ⟨F, hF, hsel⟩
    refine ⟨ins G F D, ⟨hF, fun _ _ hx hy h => .inl ⟨hx, hy, h⟩⟩, fun A hA hc hd => ?_⟩
    have hAG : Indep G A := Completes.indep (H := ins G F D)
      ⟨hF, fun _ _ hx hy h => .inl ⟨hx, hy, h⟩⟩ hA hd
    obtain ⟨x, hx, y, hy, h⟩ := hsel A hAG hc hd
    exact hA x hx y hy (.inr h)

/-- One cut meets every member of a family iff one can choose an edge in each member so that all
chosen edges together form a bipartite graph. -/
theorem cut_iff_selector (E : SimpleGraph V) (𝓐 : Set (Finset V)) :
    (∃ c : V → Bool, ∀ A ∈ 𝓐, ∃ x ∈ A, ∃ y ∈ A, E.Adj x y ∧ c x ≠ c y) ↔
      ∃ S ≤ E, (∃ c : V → Bool, ∀ x y, S.Adj x y → c x ≠ c y) ∧
        ∀ A ∈ 𝓐, ∃ x ∈ A, ∃ y ∈ A, S.Adj x y := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨cut E c, fun _ _ h => h.1, ⟨c, fun _ _ h => h.2⟩, h⟩
  · rintro ⟨S, hS, ⟨c, hc⟩, h⟩
    refine ⟨c, fun A hA => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := h A hA
    exact ⟨x, hx, y, hy, hS hxy, hc x y hxy⟩

/-! ## First moment over all cuts -/

/-- Colourings that copy a value at each `y ∈ R` from `π y ∉ R`. -/
theorem copy_count [Fintype V] [DecidableEq V] (R : Finset V) (π : V → V)
    (hπ : ∀ y ∈ R, π y ∉ R) :
    (univ.filter fun c : V → Bool => ∀ y ∈ R, c y = c (π y)).card * 2 ^ R.card ≤
      2 ^ Fintype.card V := by
  have h1 : (univ.filter fun c : V → Bool => ∀ y ∈ R, c y = c (π y)).card ≤
      Fintype.card ({v // v ∉ R} → Bool) := by
    refine card_le_card_of_injOn (fun c v => c v.1) (fun _ _ => mem_univ _) ?_
    intro c hc c' hc' h
    have h' : ∀ v, v ∉ R → c v = c' v := fun v hv => congrFun h ⟨v, hv⟩
    funext v
    by_cases hv : v ∈ R
    · rw [(mem_filter.1 (mem_coe.1 hc)).2 v hv, (mem_filter.1 (mem_coe.1 hc')).2 v hv]
      exact h' _ (hπ v hv)
    · exact h' v hv
  have h2 : Fintype.card {v // v ∉ R} + R.card = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun v => v ∈ R)
    rw [Fintype.card_coe] at this
    have := R.card_le_univ
    omega
  rw [Fintype.card_fun, Fintype.card_bool] at h1
  calc _ ≤ 2 ^ Fintype.card {v // v ∉ R} * 2 ^ R.card := Nat.mul_le_mul_right _ h1
    _ = _ := by rw [← pow_add, h2]

/-- `A` contains a star forest with at least `r` leaves, all edges in `E` (a matching of size `r`
is a special case): leaves `R`, centres `π y ∈ A \ R`. -/
def StarForest (E : SimpleGraph V) (A : Finset V) (r : ℕ) : Prop :=
  ∃ (R : Finset V) (π : V → V), r ≤ R.card ∧ R ⊆ A ∧ ∀ y ∈ R, π y ∈ A ∧ π y ∉ R ∧ E.Adj y (π y)

open Classical in
/-- Independent `a`-sets avoiding `X`. -/
noncomputable def surv [Fintype V] (G : SimpleGraph V) (a : ℕ) (X : Finset V) : Finset (Finset V) :=
  univ.filter fun A => Indep G A ∧ A.card = a ∧ Disjoint A X

theorem mem_surv [Fintype V] {G : SimpleGraph V} {a : ℕ} {X A : Finset V} :
    A ∈ surv G a X ↔ Indep G A ∧ A.card = a ∧ Disjoint A X := by simp [surv]

/-- **Exponentially many survivors.** Below the gap, if every surviving maximum independent set
contains an eligible star forest with `r` leaves, there are at least `2^r` survivors. -/
theorem two_pow_le_surv [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : V → κ} (hG : TF G)
    (hp : ∀ x y, G.Adj x y → p x ≠ p y) {b : ℕ}
    (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2)) (D T : Finset V)
    (hT : classicalRamsey 3 (b + 1) + (D ∪ T).card < classicalRamsey 3 (b + 2)) {r : ℕ}
    (hr : ∀ A, Indep G A → A.card = b + 1 → Disjoint A (D ∪ T) → StarForest (elig G p D) A r) :
    2 ^ r ≤ (surv G (b + 1) (D ∪ T)).card := by
  classical
  set S := surv G (b + 1) (D ∪ T) with hS
  let mono : Finset V → Finset (V → Bool) := fun A =>
    univ.filter fun c => ∀ x ∈ A, ∀ y ∈ A, (elig G p D).Adj x y → c x = c y
  have hcover : (univ : Finset (V → Bool)) ⊆ S.biUnion mono := by
    intro c _
    obtain ⟨A, h1, h2, h3, h4⟩ := cut_survivor hG hp hn D T hT c
    exact mem_biUnion.2 ⟨A, mem_surv.2 ⟨h1, h2, h3⟩, mem_filter.2 ⟨mem_univ _, h4⟩⟩
  have hsmall : ∀ A ∈ S, (mono A).card * 2 ^ r ≤ 2 ^ Fintype.card V := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := mem_surv.1 hA
    obtain ⟨R, π, hrR, hRA, hπ⟩ := hr A h1 h2 h3
    have hsub : mono A ⊆ univ.filter fun c : V → Bool => ∀ y ∈ R, c y = c (π y) := fun c hc =>
      mem_filter.2 ⟨mem_univ _, fun y hy =>
        (mem_filter.1 hc).2 y (hRA hy) (π y) (hπ y hy).1 (hπ y hy).2.2⟩
    exact (Nat.mul_le_mul (card_le_card hsub) (Nat.pow_le_pow_right (by norm_num) hrR)).trans
      (copy_count R π fun y hy => (hπ y hy).2.1)
  have h1 := (card_le_card hcover).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h1
  have h2 : 2 ^ Fintype.card V * 2 ^ r ≤ 2 ^ Fintype.card V * S.card :=
    calc _ ≤ (∑ A ∈ S, (mono A).card) * 2 ^ r := Nat.mul_le_mul_right _ h1
      _ = ∑ A ∈ S, (mono A).card * 2 ^ r := sum_mul _ _ _
      _ ≤ ∑ _A ∈ S, 2 ^ Fintype.card V := sum_le_sum hsmall
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-! ## Common-neighbour incidence -/

/-- Ordered pairs in `B`, counted by common neighbours outside `D`. -/
theorem codegree_sum [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B D : Finset V) :
    ∑ q ∈ B.offDiag, ((univ \ D).filter fun z => G.Adj q.1 z ∧ G.Adj q.2 z).card =
      ∑ z ∈ univ \ D, (B.filter fun x => G.Adj x z).card * ((B.filter fun x => G.Adj x z).card - 1) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← card_filter, ← card_filter, Nat.mul_sub_one, ← offDiag_card]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_offDiag]
  tauto

end finite

/-! ## Certificates, and duality with edge surgery -/

/-- Some critical `(3,k+1)`-host has a deletion of size `d` and a triangle-free completion with no
independent `k`-set on the survivors. -/
def HasCompletion (k d : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G H : SimpleGraph V) (D : Finset V),
    Fintype.card V + 1 = classicalRamsey 3 (k + 1) ∧ TF G ∧ Cap G k ∧ Completes G H D ∧
      D.card = d ∧ ∀ A, Indep H A → Disjoint A D → A.card + 1 ≤ k

/-- **Finite bridge.** -/
theorem HasCompletion.gap {k d : ℕ} (hk : 1 ≤ k) (h : HasCompletion k d) :
    classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + d := by
  obtain ⟨V, _, G, H, D, hn, -, -, h, hd, hA⟩ := h
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have := delete_ramsey (b := b) h.1 D fun A h1 h2 => by have := hA A h1 h2; omega
  omega

/-- **Duality.** Deleting exactly the gap and completing is the reverse of an edge surgery gaining
exactly the gap: one exists on some critical host at `k + 1` iff the other does at `k`. -/
theorem surgery_iff_completion {k d : ℕ} (hk : 1 ≤ k)
    (hd : classicalRamsey 3 k + d = classicalRamsey 3 (k + 1)) :
    Nonempty (LowerWitness k d) ↔ HasCompletion k d := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  constructor
  · rintro ⟨L⟩
    have hcrit : L.n + 1 = classicalRamsey 3 (a + 1) := L.critical
    have hv : ValidSurgery L.G L.F L.H L.P a := L.valid
    have h1 := hv.gain (by simpa using hcrit)
    have h2 := L.gain
    rw [Fintype.card_fin] at h1
    change _ = classicalRamsey 3 (a + 2) at hd
    have hg : L.g = d := by omega
    have hD : ∀ x : Fin L.n ⊕ Fin L.g, x ∉ univ.filter (fun x => x.isRight = true) →
        ∃ v, x = .inl v := by
      rintro (v | w) hx
      · exact ⟨v, rfl⟩
      · simp at hx
    refine ⟨Fin L.n ⊕ Fin L.g, inferInstance, ext L.F L.H (portRel L.P), ext L.G ⊥ fun _ _ => False,
      univ.filter fun x => x.isRight = true, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · change _ = classicalRamsey 3 (a + 2)
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · exact port_tf (tf_anti hv.le hv.host_tf) hv.gadget_tf hv.port_indep hv.port_disj
    · exact (two_class_iff hv.le _ _ _).2 ⟨hv.old, hv.new⟩
    · exact (ext_tf_iff _ _ _).2 ⟨hv.host_tf, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim,
        fun _ _ _ h => h.elim⟩
    · intro x y hx hy h
      obtain ⟨u, rfl⟩ := hD x hx
      obtain ⟨v, rfl⟩ := hD y hy
      exact hv.le h
    · have : (univ.filter fun x : Fin L.n ⊕ Fin L.g => x.isRight = true) =
          univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (v | w) <;> simp
      rw [this, card_map, card_univ, Fintype.card_fin, hg]
    · intro A hA hdis
      obtain ⟨I, J, rfl⟩ := exists_disjSum A
      have hJ : J = ∅ := eq_empty_of_forall_notMem fun w hw =>
        Finset.disjoint_left.1 hdis (inr_mem_disjSum.2 hw) (by simp)
      have h3 := hv.host_cap I ((indep_disjSum_iff _ _ _ _ _).1 hA).1
      rw [card_disjSum, hJ, card_empty]
      omega
  · rintro ⟨V, _, G, H, D, hn, hG, hC, hH, hDd, hA⟩
    change _ = classicalRamsey 3 (a + 2) at hd hn
    have hcard : Fintype.card {v // v ∉ D} + d = Fintype.card V := by
      have := Fintype.card_subtype_compl (fun v => v ∈ D)
      rw [Fintype.card_coe] at this
      have := D.card_le_univ
      omega
    let e₁ : Fin (Fintype.card {v // v ∉ D}) ≃ {v // v ∉ D} := (Fintype.equivFin _).symm
    let e₂ : Fin d ≃ {v // v ∈ D} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hDd])).symm
    let f₁ : Fin (Fintype.card {v // v ∉ D}) ↪ V := e₁.toEmbedding.trans (Function.Embedding.subtype _)
    let f₂ : Fin d ↪ V := e₂.toEmbedding.trans (Function.Embedding.subtype _)
    have h1 : ∀ i, f₁ i ∉ D := fun i => (e₁ i).2
    have h2 : ∀ i, f₂ i ∈ D := fun i => (e₂ i).2
    let f : Fin (Fintype.card {v // v ∉ D}) ⊕ Fin d ↪ V := ⟨Sum.elim f₁ f₂, by
      rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [f₁.injective h]
      · exact absurd (h ▸ h2 y) (h1 x)
      · exact absurd (h ▸ h2 x) (h1 y)
      · rw [f₂.injective h]⟩
    let P : Fin d → Finset (Fin (Fintype.card {v // v ∉ D})) :=
      fun w => univ.filter fun v => G.Adj (f₁ v) (f₂ w)
    have hP : ∀ v w, v ∈ P w ↔ G.Adj (f₁ v) (f₂ w) := fun v w => by simp [P]
    have hext : ext (G.comap f₁) (G.comap f₂) (portRel P) = G.comap f := by
      ext (x | x) (y | y)
      · rfl
      · exact hP x y
      · exact (hP y x).trans (G.adj_comm _ _)
      · rfl
    have hle : G.comap f₁ ≤ H.comap f₁ := fun x y h => hH.2 _ _ (h1 x) (h1 y) h
    have hcap : Cap (ext (G.comap f₁) (G.comap f₂) (portRel P)) (a + 1) := hext ▸ hC.comap f
    obtain ⟨hold, hnew⟩ := (two_class_iff hle _ _ _).1 hcap
    refine ⟨⟨_, d, H.comap f₁, G.comap f₁, G.comap f₂, P, by omega, ⟨hle, hH.1.comap _, ?_,
      hG.comap _, ?_, ?_, hold, hnew⟩, le_rfl⟩⟩
    · intro A hAi
      rw [← card_map f₁]
      have := hA (A.map f₁) (by
        intro p hp q hq
        obtain ⟨u, hu, rfl⟩ := mem_map.1 hp
        obtain ⟨v, hv, rfl⟩ := mem_map.1 hq
        exact hAi u hu v hv) (by
        rw [Finset.disjoint_left]
        intro p hp
        obtain ⟨u, -, rfl⟩ := mem_map.1 hp
        exact h1 u)
      simpa using this
    · intro w x hx y hy hxy
      exact hG _ _ _ hxy ((hP y w).1 hy) ((hP x w).1 hx)
    · intro x y hxy
      rw [Finset.disjoint_left]
      exact fun v hx hy => hG _ _ _ ((hP v x).1 hx) hxy ((hP v y).1 hy)

/-- Sanity check: `R(3,3) - R(3,2) = 3` is attained by a surgery, hence by a completion. -/
theorem hasCompletion_two_three : HasCompletion 2 3 :=
  (surgery_iff_completion (by norm_num) (by
    rw [ramsey_three_two]; exact ramsey_three_three.symm)).1 (lowerWitness_three 2 le_rfl)

/-! ## Bridges to the source targets -/

/-- `G_SMALL_COMPLETION`, polarity PROVE, open: completions of cost `≤ ε k` for all large `k`. -/
def G_SMALL_COMPLETION : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ d : ℕ, HasCompletion k d ∧ (d : ℝ) ≤ ε * k

/-- `G_GAP_ATTAINED`, polarity PROVE, open: for large `k` some edge surgery gains the whole gap. -/
def G_GAP_ATTAINED : Prop := ∀ᶠ k : ℕ in atTop, ∃ d : ℕ,
  classicalRamsey 3 k + d = classicalRamsey 3 (k + 1) ∧ Nonempty (LowerWitness k d)

theorem partII_of_completion (h : G_SMALL_COMPLETION) : ErdosPartII :=
  partII_iff.2 fun ε hε => by
    filter_upwards [h ε hε, eventually_ge_atTop 1] with k ⟨d, h1, h2⟩ hk
    have : (classicalRamsey 3 (k + 1) : ℝ) ≤ classicalRamsey 3 k + d := by exact_mod_cast h1.gap hk
    linarith

/-- **If gaps are attained by surgeries, both frontiers are exact.** -/
theorem frontiers_exact_of_attained (h : G_GAP_ATTAINED) :
    (ErdosPartI ↔ G_EVENTUAL_RAMSEY_FRONTIER) ∧ (ErdosPartII ↔ G_SMALL_COMPLETION) := by
  refine ⟨⟨fun hI m => ?_, partI_of_frontier⟩, ⟨fun hII ε hε => ?_, partII_of_completion⟩⟩
  · filter_upwards [h, partI_iff.1 hI m] with k ⟨d, hd, ⟨L⟩⟩ hm
    exact ⟨{ L with gain := le_trans (by omega) L.gain }⟩
  · filter_upwards [h, partII_iff.1 hII ε hε, eventually_ge_atTop 1] with k ⟨d, hd, hL⟩ hk hk1
    refine ⟨d, (surgery_iff_completion hk1 hd).1 hL, ?_⟩
    have : (classicalRamsey 3 k : ℝ) + d = classicalRamsey 3 (k + 1) := by exact_mod_cast hd
    linarith

/-! ## Completion is strictly stronger than blocking (non-critical example) -/

def cyc7 : SimpleGraph (Fin 7) := ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6)]
/-- The path `0 1 2 3 4` closed by the inserted edge `04`; vertices `5, 6` are isolated. -/
def cyc7H : SimpleGraph (Fin 7) := ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
instance : DecidableRel cyc7.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)
instance : DecidableRel cyc7H.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

def cyc7Max : List (Finset (Fin 7)) :=
  [{0, 2, 4}, {1, 3, 5}, {2, 4, 6}, {0, 3, 5}, {1, 4, 6}, {0, 2, 5}, {1, 3, 6}]

/-- In `C₇` no two vertices meet all independent triples, but deleting `{5,6}` and inserting the
single edge `04` destroys them all. `C₇` is not Ramsey-critical. -/
theorem c7_separation : TF cyc7 ∧ Cap cyc7 3 ∧
    (∀ T : Finset (Fin 7), T.card ≤ 2 → ∃ I, Indep cyc7 I ∧ I.card = 3 ∧ Disjoint I T) ∧
    Completes cyc7 cyc7H {5, 6} ∧
    ∀ A, Indep cyc7H A → Disjoint A {5, 6} → A.card + 1 ≤ 3 := by
  have hl : ∀ I ∈ cyc7Max, (∀ x ∈ I, ∀ y ∈ I, ¬ cyc7.Adj x y) ∧ I.card = 3 := by decide +kernel
  have hT : ∀ T : Finset (Fin 7), T.card ≤ 2 → ∃ I ∈ cyc7Max, Disjoint I T := by decide +kernel
  refine ⟨by unfold TF; decide +kernel, by unfold Cap Indep; decide +kernel, fun T h => ?_,
    ⟨by unfold TF; decide +kernel, by decide +kernel⟩, by unfold Indep; decide +kernel⟩
  obtain ⟨I, hI, hd⟩ := hT T h
  exact ⟨I, (hl I hI).1, (hl I hI).2, hd⟩

end Erdos544.Completion

#print axioms Erdos544.Completion.completion_resilient
#print axioms Erdos544.Completion.saturated_two_neighbours
#print axioms Erdos544.Completion.ins_tf
#print axioms Erdos544.Completion.cut_survivor
#print axioms Erdos544.Completion.completion_iff_selector
#print axioms Erdos544.Completion.cut_iff_selector
#print axioms Erdos544.Completion.two_pow_le_surv
#print axioms Erdos544.Completion.codegree_sum
#print axioms Erdos544.Completion.surgery_iff_completion
#print axioms Erdos544.Completion.hasCompletion_two_three
#print axioms Erdos544.Completion.partII_of_completion
#print axioms Erdos544.Completion.frontiers_exact_of_attained
#print axioms Erdos544.Completion.c7_separation
