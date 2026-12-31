import Erdos544.RamseyDeficitProfile

/-!
# Maximal-independent-set coverage

A gadget `H` on `W` is attached to a host `G` on `V` through ports `P w : Finset V`. The cap of
the join is decided by maximal independent host sets, with a subtraction-free inequality.
`classicalRamsey` is the textual copy in `Erdos544.RamseyExtensionProfile`.
-/

namespace Erdos544.Cover

open Finset SimpleGraph Erdos544.Ext Erdos544.Deficit

variable {V W : Type*}

/-- Cross-incidence of a port map. -/
def portRel (P : W → Finset V) (v : V) (w : W) : Prop := v ∈ P w

/-- Inclusion-maximal (not necessarily maximum) independent set. -/
def MaxIndep (G : SimpleGraph V) (M : Finset V) : Prop :=
  Indep G M ∧ ∀ N, Indep G N → M ⊆ N → N = M

theorem indep_subset {G : SimpleGraph V} {A B : Finset V} (h : Indep G B) (hs : A ⊆ B) :
    Indep G A := fun u hu v hv => h u (hs hu) v (hs hv)

theorem exists_maxIndep [Fintype V] {G : SimpleGraph V} {I : Finset V} (hI : Indep G I) :
    ∃ M, I ⊆ M ∧ MaxIndep G M := by
  classical
  obtain ⟨M, hM, hmax⟩ := (univ.filter fun M => I ⊆ M ∧ Indep G M).exists_max_image card
    ⟨I, by simp [hI]⟩
  simp only [mem_filter, mem_univ, true_and] at hM hmax
  exact ⟨M, hM.1, hM.2, fun N hN hMN =>
    (eq_of_subset_of_card_le hMN (hmax N ⟨hM.1.trans hMN, hN⟩)).symm⟩

section cover
variable [DecidableEq V]

/-- Union of the ports indexed by `J`. -/
def U (P : W → Finset V) (J : Finset W) : Finset V := J.biUnion P

/-- The coverage inequality for the row `M` and the gadget set `J`. -/
def Covers (P : W → Finset V) (N : ℕ) (M : Finset V) (J : Finset W) : Prop :=
  M.card + J.card ≤ N + (M ∩ U P J).card

theorem disjoint_U {P : W → Finset V} {I : Finset V} {J : Finset W} :
    Disjoint I (U P J) ↔ ∀ v ∈ I, ∀ w ∈ J, ¬ portRel P v w := by
  simp only [U, Finset.disjoint_left, mem_biUnion, not_exists, not_and, portRel]

/-- **Fixed-set deletion lemma.** -/
theorem deletion_iff [Fintype V] {G : SimpleGraph V} (D : Finset V) (j N : ℕ) :
    (∀ I, Indep G I → Disjoint I D → I.card + j ≤ N) ↔
      ∀ M, MaxIndep G M → M.card + j ≤ N + (M ∩ D).card := by
  constructor
  · intro h M hM
    have h1 := h (M \ D) (indep_subset hM.1 sdiff_subset) sdiff_disjoint
    have h2 := card_sdiff_add_card_inter M D
    omega
  · intro h I hI hd
    obtain ⟨M, hIM, hM⟩ := exists_maxIndep hI
    have h1 := h M hM
    have h2 := card_sdiff_add_card_inter M D
    have h3 : I ⊆ M \ D := fun x hx =>
      mem_sdiff.2 ⟨hIM hx, fun hx' => Finset.disjoint_left.1 hd hx hx'⟩
    have h4 := card_le_card h3
    omega

/-- Simultaneous independence-deletion form of the cap. -/
theorem cap_iff_deletion {G : SimpleGraph V} {H : SimpleGraph W} (P : W → Finset V) (N : ℕ) :
    Cap (ext G H (portRel P)) N ↔
      ∀ J, Indep H J → ∀ I, Indep G I → Disjoint I (U P J) → I.card + J.card ≤ N := by
  rw [cap_ext_iff]
  exact ⟨fun h J hJ I hI hd => h I J hI hJ (disjoint_U.1 hd),
    fun h I J hI hJ hd => h J hJ I hI (disjoint_U.2 hd)⟩

/-- **Exact maximal coverage criterion.** Take `N = a + s`. No cap on `G` is needed. -/
theorem cap_iff_maxCover [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : W → Finset V) (N : ℕ) :
    Cap (ext G H (portRel P)) N ↔
      ∀ M, MaxIndep G M → ∀ J, Indep H J → Covers P N M J := by
  rw [cap_iff_deletion]
  constructor
  · exact fun h M hM J hJ => (deletion_iff (U P J) J.card N).1 (h J hJ) M hM
  · exact fun h J hJ => (deletion_iff (U P J) J.card N).2 fun M hM => h M hM J hJ

/-- **Cutoff.** Only rows with `N < |M| + |J|` need testing. -/
theorem cap_iff_maxCover_cutoff [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (P : W → Finset V) (N : ℕ) :
    Cap (ext G H (portRel P)) N ↔
      ∀ M, MaxIndep G M → ∀ J, Indep H J → N < M.card + J.card → Covers P N M J := by
  rw [cap_iff_maxCover]
  refine ⟨fun h M hM J hJ _ => h M hM J hJ, fun h M hM J hJ => ?_⟩
  by_cases hc : N < M.card + J.card
  · exact h M hM J hJ hc
  · unfold Covers; omega

/-- **Row dominance**: a larger gadget set covering no more of `M` is the harder test. -/
theorem Covers.dominates {P : W → Finset V} {N : ℕ} {M : Finset V} {J₁ J₂ : Finset W}
    (h : Covers P N M J₁) (hc : J₂.card ≤ J₁.card) (hu : M ∩ U P J₁ ⊆ M ∩ U P J₂) :
    Covers P N M J₂ := by
  have := card_le_card hu
  unfold Covers at *; omega

theorem Covers.mono {P Q : W → Finset V} (hPQ : ∀ w, P w ⊆ Q w) {N : ℕ} {M : Finset V}
    {J : Finset W} (h : Covers P N M J) : Covers Q N M J := by
  have := card_le_card (inter_subset_inter (Subset.refl M) (biUnion_mono fun w (_ : w ∈ J) => hPQ w))
  unfold Covers U at *; omega

omit [DecidableEq V] in
/-- Enlarging ports preserves the cap (but not triangle-freeness if `H` has edges). -/
theorem cap_mono_ports {G : SimpleGraph V} {H : SimpleGraph W} {P Q : W → Finset V}
    (hPQ : ∀ w, P w ⊆ Q w) {N : ℕ} (h : Cap (ext G H (portRel P)) N) :
    Cap (ext G H (portRel Q)) N := by
  rw [cap_ext_iff] at h ⊢
  exact fun I J hI hJ hd => h I J hI hJ fun v hv w hw hp => hd v hv w hw (hPQ w hp)

omit [DecidableEq V] in
/-- Port conditions for triangle-freeness. -/
theorem port_tf {G : SimpleGraph V} {H : SimpleGraph W} {P : W → Finset V} (hG : TF G) (hH : TF H)
    (hP : ∀ w, Indep G (P w)) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y)) :
    TF (ext G H (portRel P)) :=
  join_tf hG hH (fun w v v' h h' => hP w v h v' h')
    (fun _ x y h h' hxy => Finset.disjoint_left.1 (hd x y hxy) h h')

/-! ## Edgeless gadgets -/

omit [DecidableEq V] in
/-- **Lossless restriction to maximal ports** for edgeless gadgets. -/
theorem edgeless_maximalize [Fintype V] {G : SimpleGraph V} {N : ℕ} :
    (∃ P : W → Finset V, (∀ w, Indep G (P w)) ∧ Cap (ext G (⊥ : SimpleGraph W) (portRel P)) N) ↔
    ∃ Q : W → Finset V, (∀ w, MaxIndep G (Q w)) ∧
      Cap (ext G (⊥ : SimpleGraph W) (portRel Q)) N := by
  constructor
  · rintro ⟨P, hP, hc⟩
    choose Q hPQ hQ using fun w => exists_maxIndep (hP w)
    exact ⟨Q, hQ, cap_mono_ports hPQ hc⟩
  · rintro ⟨Q, hQ, hc⟩
    exact ⟨Q, fun w => (hQ w).1, hc⟩

/-- **Edgeless characterization**, triangle-freeness included. -/
theorem edgeless_iff {G : SimpleGraph V} (hG : TF G) (P : W → Finset V) (N : ℕ) :
    (TF (ext G (⊥ : SimpleGraph W) (portRel P)) ∧ Cap (ext G (⊥ : SimpleGraph W) (portRel P)) N) ↔
      (∀ w, Indep G (P w)) ∧
        ∀ (J : Finset W) (I : Finset V), Indep G I → Disjoint I (U P J) → I.card + J.card ≤ N := by
  rw [cap_iff_deletion]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun w u hu v hv => ((ext_tf_iff _ _ _).1 h1).2.2.1 w u v hu hv,
      fun J I hI hd => h2 J (fun _ _ _ _ h => h) I hI hd⟩
  · rintro ⟨h1, h2⟩
    exact ⟨port_tf hG (fun _ _ _ h => h.elim) h1 (fun _ _ h => h.elim), fun J _ I hI hd => h2 J I hI hd⟩

omit [DecidableEq V] in
/-- Available-port form: one test per independent host set. -/
theorem edgeless_iff_avail [Fintype W] {G : SimpleGraph V} (P : W → Finset V) (N : ℕ) :
    Cap (ext G (⊥ : SimpleGraph W) (portRel P)) N ↔
      ∀ I, Indep G I → I.card + (avail (portRel P) I).card ≤ N := by
  rw [cap_ext_iff]
  constructor
  · exact fun h I hI => h I _ hI (fun _ _ _ _ h => h) fun v hv w hw => mem_avail.1 hw v hv
  · intro h I J hI _ hd
    have h1 : J ⊆ avail (portRel P) I := fun w hw => mem_avail.2 fun v hv => hd v hv w hw
    have := card_le_card h1
    have := h I hI
    omega

/-! ## Gadgets of independence number at most two, one step -/

/-- **Compressed criterion.** For `α(G) ≤ a`, `α(H) ≤ 2` and allowance one, only independent
`a`-sets matter, and each must meet `P x ∪ P y` for every non-adjacent pair `x ≠ y`. -/
theorem cap_two_iff {G : SimpleGraph V} {H : SimpleGraph W} {a : ℕ} (hG : Cap G a) (hH : Cap H 2)
    (P : W → Finset V) :
    Cap (ext G H (portRel P)) (a + 1) ↔
      ∀ M, Indep G M → M.card = a → ∀ x y, x ≠ y → ¬ H.Adj x y →
        (M ∩ (P x ∪ P y)).Nonempty := by
  classical
  rw [cap_ext_iff]
  constructor
  · intro h M hM hc x y hxy hn
    by_contra he
    have hmiss : ∀ v ∈ M, v ∉ P x ∧ v ∉ P y := by
      intro v hv
      have : v ∉ M ∩ (P x ∪ P y) := by rw [not_nonempty_iff_eq_empty.1 he]; simp
      simpa [hv] using this
    have := h M {x, y} hM (by
      intro p hp q hq
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq]
      · exact SimpleGraph.irrefl _
      · exact hn
      · exact fun h => hn h.symm
      · exact SimpleGraph.irrefl _) (by
      intro v hv w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw <;> rw [hw]
      · exact (hmiss v hv).1
      · exact (hmiss v hv).2)
    rw [card_pair hxy] at this
    omega
  · intro h I J hI hJ hd
    have h1 := hG I hI
    have h2 := hH J hJ
    by_contra hlt
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (by omega : J.card = 2)
    obtain ⟨v, hv⟩ := h I hI (by omega) x y hxy (hJ x (by simp) y (by simp))
    simp only [mem_inter, mem_union] at hv
    rcases hv.2 with hp | hp
    · exact hd v hv.1 x (by simp) hp
    · exact hd v hv.1 y (by simp) hp

/-- **Ramsey transfer for port systems.** -/
theorem cover_transfer [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {a s : ℕ}
    {P : W → Finset V} (hG : TF G) (hH : TF H) (hP : ∀ w, Indep G (P w))
    (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y))
    (hc : ∀ M, MaxIndep G M → ∀ J, Indep H J → a + s < M.card + J.card → Covers P (a + s) M J) :
    Fintype.card V + Fintype.card W < classicalRamsey 3 (a + s + 1) := by
  have := card_lt_ramsey (port_tf hG hH hP hd) ((cap_iff_maxCover_cutoff P (a + s)).2 hc)
  rwa [Fintype.card_sum] at this

/-- One-step transfer for gadgets with `α(H) ≤ 2`. -/
theorem cap_two_transfer [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} {a : ℕ}
    {P : W → Finset V} (hG : TF G) (hC : Cap G a) (hH : TF H) (hH2 : Cap H 2)
    (hP : ∀ w, Indep G (P w)) (hd : ∀ x y, H.Adj x y → Disjoint (P x) (P y))
    (hc : ∀ M, Indep G M → M.card = a → ∀ x y, x ≠ y → ¬ H.Adj x y →
      (M ∩ (P x ∪ P y)).Nonempty) :
    Fintype.card V + Fintype.card W < classicalRamsey 3 (a + 2) := by
  have := card_lt_ramsey (port_tf hG hH hP hd) ((cap_two_iff hC hH2 P).2 hc)
  rwa [Fintype.card_sum] at this

/-! ## Structural corollaries: independent transversals -/

/-- `A` is independent and meets every independent `a`-set. -/
def Transversal (G : SimpleGraph V) (a : ℕ) (A : Finset V) : Prop :=
  Indep G A ∧ ∀ M, Indep G M → M.card = a → (M ∩ A).Nonempty

def path4 : SimpleGraph (Fin 4) := ofEdges [(0, 1), (1, 2), (2, 3)]
def cyc5 : SimpleGraph (Fin 5) := ofEdges [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
instance : DecidableRel path4.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)
instance : DecidableRel cyc5.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

theorem cyc5_tf : TF cyc5 := by unfold TF; decide
theorem cyc5_cap : Cap cyc5 2 := by unfold Cap Indep; decide +kernel
theorem path4_tf : TF path4 := by unfold TF; decide
theorem path4_cap : Cap path4 2 := by unfold Cap Indep; decide +kernel

omit [DecidableEq V] in
theorem indep_empty {G : SimpleGraph V} : Indep G ∅ := fun u hu => absurd hu (notMem_empty u)

/-- One independent transversal gives four more vertices in one step. -/
theorem four_of_transversal [Fintype V] {G : SimpleGraph V} {a : ℕ} (hG : TF G) (hC : Cap G a)
    {A : Finset V} (hA : Transversal G a A) :
    Fintype.card V + 4 < classicalRamsey 3 (a + 2) := by
  have := cap_two_transfer (H := path4) (P := ![A, ∅, ∅, A]) hG hC path4_tf path4_cap
    (by intro w; fin_cases w <;> first | exact hA.1 | exact indep_empty)
    (by
      intro x y hxy
      have : ∀ x y, path4.Adj x y → (x = 1 ∨ x = 2) ∨ (y = 1 ∨ y = 2) := by decide
      rcases this x y hxy with (rfl | rfl) | (rfl | rfl) <;> simp)
    (by
      intro M hM hc x y hxy hn
      have : ∀ x y, x ≠ y → ¬ path4.Adj x y → (x = 0 ∨ x = 3) ∨ (y = 0 ∨ y = 3) := by decide
      obtain ⟨v, hv⟩ := hA.2 M hM hc
      rw [mem_inter] at hv
      refine ⟨v, mem_inter.2 ⟨hv.1, mem_union.2 ?_⟩⟩
      rcases this x y hxy hn with (rfl | rfl) | (rfl | rfl)
      · exact .inl hv.2
      · exact .inl hv.2
      · exact .inr hv.2
      · exact .inr hv.2)
  simpa using this

/-- **Two disjoint independent transversals give five more vertices in one step.** -/
theorem five_of_transversals [Fintype V] {G : SimpleGraph V} {a : ℕ} (hG : TF G) (hC : Cap G a)
    {A B : Finset V} (hA : Transversal G a A) (hB : Transversal G a B) (hAB : Disjoint A B) :
    Fintype.card V + 5 < classicalRamsey 3 (a + 2) := by
  have := cap_two_transfer (H := cyc5) (P := ![A, B, A, B, ∅]) hG hC cyc5_tf cyc5_cap
    (by intro w; fin_cases w <;> first | exact hA.1 | exact hB.1 | exact indep_empty)
    (by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> first
        | exact absurd hxy (by decide)
        | exact hAB
        | exact hAB.symm
        | exact disjoint_empty_left _
        | exact disjoint_empty_right _)
    (by
      intro M hM hc x y hxy hn
      have key : ∀ x y : Fin 5, x ≠ y → ¬ cyc5.Adj x y → x ≠ 4 ∨ y ≠ 4 := by decide
      have hit : ∀ w : Fin 5, w ≠ 4 → (M ∩ (![A, B, A, B, ∅] : Fin 5 → Finset V) w).Nonempty := by
        intro w hw
        fin_cases w
        · exact hA.2 M hM hc
        · exact hB.2 M hM hc
        · exact hA.2 M hM hc
        · exact hB.2 M hM hc
        · exact absurd rfl hw
      rcases key x y hxy hn with h | h
      · exact (hit x h).mono (inter_subset_inter_left subset_union_left)
      · exact (hit y h).mono (inter_subset_inter_left subset_union_right))
  simpa using this

/-- If the gap is at most four, no critical graph has two disjoint independent transversals. -/
theorem no_disjoint_transversals {n a : ℕ} {G : SimpleGraph (Fin n)}
    (hn : n + 1 = classicalRamsey 3 (a + 1)) (hG : TF G) (hC : Cap G a)
    (hgap : classicalRamsey 3 (a + 2) ≤ classicalRamsey 3 (a + 1) + 4) {A B : Finset (Fin n)}
    (hA : Transversal G a A) (hB : Transversal G a B) : ¬ Disjoint A B := fun h => by
  have := five_of_transversals hG hC hA hB h
  rw [Fintype.card_fin] at this
  omega

end cover

/-! ## A kernel-checkable certificate format -/

/-- Host-side test: every independent set has size `< a`, or size `a` and meets each listed set. -/
def rowTest {n : ℕ} (a : ℕ) (D : List (Finset (Fin n))) (I : List (Fin n)) : Bool :=
  decide (I.length < a) || (decide (I.length = a) && D.all fun S => I.any fun v => decide (v ∈ S))

/-- Soundness of the finite coverage checker, by the enumerator `chk`. -/
theorem rowTest_sound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ}
    {D : List (Finset (Fin n))}
    (h : chk (fun x y => decide (G.Adj x y)) (rowTest a D) (List.finRange n) [] = true) :
    Cap G a ∧ ∀ M, Indep G M → M.card = a → ∀ S ∈ D, (M ∩ S).Nonempty := by
  have key : ∀ M, Indep G M → M.card < a ∨ (M.card = a ∧ ∀ S ∈ D, (M ∩ S).Nonempty) := by
    intro M hM
    have h := chk_sound (fun x => decide (x ∈ M)) (List.finRange n) [] h (by simp)
      (fun x _ hx y _ hy => by simpa using hM x (by simpa using hx) y (by simpa using hy))
    have hc : ((List.finRange n).filter (fun x => decide (x ∈ M))).length = M.card := by
      have h1 : ((List.finRange n).filter (fun x => decide (x ∈ M))).toFinset = M := by
        ext x; simp
      have h2 := List.toFinset_card_of_nodup
        ((List.nodup_finRange n).filter (fun x => decide (x ∈ M)))
      rw [h1] at h2; exact h2.symm
    simp only [rowTest, List.append_nil, List.length_reverse, hc, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · exact .inl h
    · refine .inr ⟨h1, fun S hS => ?_⟩
      obtain ⟨v, hv, hvS⟩ := h2 S hS
      exact ⟨v, mem_inter.2 ⟨by simpa using hv, hvS⟩⟩
  refine ⟨fun M hM => ?_, fun M hM hc => ?_⟩
  · rcases key M hM with h | h
    · exact h.le
    · exact h.1.le
  · rcases key M hM with h | h
    · omega
    · exact h.2

/-! ## The free apex: stars are exactly closed neighbourhoods -/

section apex

/-- The star with centre `none` and leaves `some w`. -/
def star (W : Type*) : SimpleGraph (Option W) where
  Adj x y := (x = none ∧ y ≠ none) ∨ (x ≠ none ∧ y = none)
  symm := ⟨fun _ _ h => h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.1 h.2)⟩

theorem star_tf : TF (star W) := by
  rintro (_ | u) (_ | v) (_ | w) a b c <;> simp [star] at a b c

/-- **Free apex.** An edgeless `m`-port system with allowance one gives `m + 1` new vertices. -/
theorem apex_transfer [Fintype V] [Fintype W] {G : SimpleGraph V} {a : ℕ} (hG : TF G)
    (hC : Cap G a) (P : W → Finset V) (hP : ∀ w, Indep G (P w))
    (h : ∀ I, Indep G I → I.card + (avail (portRel P) I).card ≤ a + 1) :
    Fintype.card V + Fintype.card W + 1 < classicalRamsey 3 (a + 2) := by
  classical
  let Q : Option W → Finset V := fun x => x.elim ∅ P
  have hT : TF (ext G (star W) (portRel Q)) := port_tf hG star_tf
    (by rintro (_ | w); exacts [indep_empty, hP w])
    (by
      rintro (_ | x) (_ | y) hxy
      · exact absurd hxy (SimpleGraph.irrefl _)
      · exact disjoint_empty_left _
      · exact disjoint_empty_right _
      · simp [star] at hxy)
  have hK : Cap (ext G (star W) (portRel Q)) (a + 1) := by
    rw [cap_ext_iff]
    intro I J hI hJ hd
    by_cases hn : none ∈ J
    · have hJ1 : J ⊆ {none} := by
        intro y hy
        rw [mem_singleton]
        by_contra hy'
        exact hJ none hn y hy (.inl ⟨rfl, hy'⟩)
      have h1 := card_le_card hJ1
      have h2 := hC I hI
      rw [card_singleton] at h1
      omega
    · have hJ1 : J ⊆ (avail (portRel P) I).map Function.Embedding.some := by
        rintro (_ | w) hw
        · exact absurd hw hn
        · exact mem_map.2 ⟨w, mem_avail.2 fun v hv => hd v hv (some w) hw, rfl⟩
      have h1 := card_le_card hJ1
      have h2 := h I hI
      rw [card_map] at h1
      omega
  have := card_lt_ramsey hT hK
  rw [Fintype.card_sum, Fintype.card_option] at this
  omega

/-- The non-neighbours of `v`, other than `v`. -/
abbrev Far (G : SimpleGraph V) (v : V) := {x : V // x ≠ v ∧ ¬ G.Adj v x}

/-- The neighbours of `v`. -/
abbrev Near (G : SimpleGraph V) (v : V) := {x : V // G.Adj v x}

open Classical in
/-- The port of a neighbour `w` of `v` on the graph `G - N[v]`. -/
noncomputable def farPort [Fintype V] (G : SimpleGraph V) (v : V) (w : Near G v) :
    Finset (Far G v) := univ.filter fun x => G.Adj w.1 x.1

open Classical in
/-- **Converse of the free apex.** Deleting a closed neighbourhood from a graph with cap `a + 1`
leaves a host with cap `a` on which the deleted neighbours form an edgeless port system. -/
theorem apex_converse [Fintype V] {G : SimpleGraph V} {a : ℕ} (hG : TF G) (hC : Cap G (a + 1))
    (v : V) :
    let H : SimpleGraph (Far G v) := G.comap Subtype.val
    TF H ∧ Cap H a ∧ (∀ w, Indep H (farPort G v w)) ∧
      ∀ I, Indep H I → I.card + (avail (portRel (farPort G v)) I).card ≤ a + 1 := by
  intro H
  let e : Far G v ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let f : Near G v ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have lift : ∀ I, Indep H I → Indep G (I.map e) := by
    intro I hI x hx y hy
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
    exact hI p hp q hq
  refine ⟨hG.comap _, ?_, ?_, ?_⟩
  · intro I hI
    have hv : v ∉ I.map e := by
      intro h
      obtain ⟨p, -, hp⟩ := mem_map.1 h
      exact p.2.1 hp
    have h1 := hC _ (indep_union (A := {v}) (B := I.map e)
      (by intro x hx y hy; rw [mem_singleton.1 hx, mem_singleton.1 hy]; exact SimpleGraph.irrefl _)
      (lift I hI)
      (by
        intro x hx y hy
        obtain ⟨p, -, rfl⟩ := mem_map.1 hy
        rw [mem_singleton.1 hx]
        exact p.2.2))
    rw [card_union_of_disjoint (disjoint_singleton_left.2 hv), card_map, card_singleton] at h1
    omega
  · intro w x hx y hy hxy
    simp only [farPort, mem_filter, mem_univ, true_and] at hx hy
    exact hG _ _ _ hx hxy hy
  · intro I hI
    set J := avail (portRel (farPort G v)) I
    have hd : Disjoint (I.map e) (J.map f) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨p, -, rfl⟩ := mem_map.1 hx
      obtain ⟨q, -, hq⟩ := mem_map.1 hx'
      have hq' : q.1 = p.1 := hq
      exact p.2.2 (hq' ▸ q.2)
    have h1 := hC _ (indep_union (lift I hI)
      (show Indep G (J.map f) by
        intro x hx y hy hxy
        obtain ⟨p, -, rfl⟩ := mem_map.1 hx
        obtain ⟨q, -, rfl⟩ := mem_map.1 hy
        exact hG _ _ _ p.2 hxy q.2)
      (by
        intro x hx y hy hxy
        obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
        obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
        refine mem_avail.1 hq p hp ?_
        simp only [portRel, farPort, mem_filter, mem_univ, true_and]
        exact hxy.symm))
    rwa [card_union_of_disjoint hd, card_map, card_map] at h1

/-- Order count for the converse: `|G| = |G - N[v]| + deg v + 1`. -/
theorem card_far_near [Fintype V] (G : SimpleGraph V) (v : V) [Fintype (Far G v)]
    [Fintype (Near G v)] :
    Fintype.card V = Fintype.card (Far G v) + Fintype.card (Near G v) + 1 := by
  classical
  have h1 : Fintype.card (Far G v) = (univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x).card :=
    Fintype.card_of_subtype _ (by simp)
  have h2 : Fintype.card (Near G v) = (univ.filter fun x => G.Adj v x).card :=
    Fintype.card_of_subtype _ (by simp)
  have h3 : (univ.filter fun x => G.Adj v x).card + (univ.filter fun x => ¬ G.Adj v x).card =
      Fintype.card V := by
    rw [← card_univ (α := V)]
    convert card_filter_add_card_filter_not (s := (univ : Finset V)) (G.Adj v)
  have h4 : (univ.filter fun x => x ≠ v ∧ ¬ G.Adj v x) =
      (univ.filter fun x => ¬ G.Adj v x).erase v := by
    ext x; simp
  have h5 : ((univ.filter fun x => ¬ G.Adj v x).erase v).card + 1 =
      (univ.filter fun x => ¬ G.Adj v x).card := card_erase_add_one (by simp)
  rw [h1, h2, h4]
  omega

/-- Every vertex of a critical graph has degree at least the previous gap minus one. -/
theorem gap_le_degree [Fintype V] {G : SimpleGraph V} {a : ℕ} (hG : TF G) (hC : Cap G (a + 1))
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 2)) (v : V) [Fintype (Near G v)] :
    classicalRamsey 3 (a + 2) ≤ classicalRamsey 3 (a + 1) + Fintype.card (Near G v) + 1 := by
  classical
  have h := apex_converse hG hC v
  have h1 := card_lt_ramsey h.1 h.2.1
  have h2 := card_far_near G v
  omega

end apex

end Erdos544.Cover
