import Erdos544.RamseyCompletionCalculus
import Erdos544.RamseyTightExchange

/-!
# Mixed completions of Ramsey hosts

Delete `D` from a triangle-free host, insert the edges of `F` between survivors, and ask that the
result is triangle-free without independent `t`-sets (`MixedCert`). On a host of order
`R(3,k+1) - 1` with `t = k` this gives `R(3,k+1) - R(3,k) ≤ |D|` (`mixed_gap`).

Limits, proved below: if the host only has to be triangle-free of that order, small certificates
exist exactly when the gap is small, already with `F = ⊥` (`blocker_complete`). So such a
certificate class is a reformulation of the gap and `G_EVENTUAL_SMALL_TRANSVERSAL` is equivalent to
`ErdosPartII`. A genuine structural statement has to require the host to be a Ramsey graph.
-/

namespace Erdos544.Mixed

open Finset SimpleGraph Erdos544.Ext Erdos544.Cover Erdos544.Frontier Erdos544.Exchange
open Erdos544.Completion
open Filter (atTop eventually_ge_atTop)

variable {V : Type*}

/-- Delete `D`, insert `F`. -/
def complete (G F : SimpleGraph V) (D : Finset V) : SimpleGraph {v // v ∉ D} :=
  (G ⊔ F).comap Subtype.val

/-- The mixed certificate: no completed triangle, and every surviving independent `t`-set of `G`
spans an edge of `F`. -/
structure MixedCert (G F : SimpleGraph V) (D : Finset V) (t : ℕ) : Prop where
  tf : ¬ Tri (· ∉ D) (join G.Adj F.Adj)
  hit : Hit (· ∉ D) G.Adj F.Adj t

theorem tf_iff_tri {G : SimpleGraph V} : TF G ↔ ¬ Tri (fun _ => True) G.Adj :=
  ⟨fun h ⟨x, y, z, _, h1, h2, h3⟩ => h x y z h1 h2 h3.symm,
    fun h x y z h1 h2 h3 => h ⟨x, y, z, ⟨trivial, trivial, trivial⟩, h1, h2, h3.symm⟩⟩

theorem not_tri_of_tf {G : SimpleGraph V} (hG : TF G) (S : V → Prop) : ¬ Tri S G.Adj :=
  fun ⟨x, y, z, _, h1, h2, h3⟩ => hG x y z h1 h2 h3.symm

theorem complete_tf_iff {G F : SimpleGraph V} {D : Finset V} :
    TF (complete G F D) ↔ ¬ Tri (· ∉ D) (join G.Adj F.Adj) := by
  constructor
  · rintro h ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    exact h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h1 h2 (SimpleGraph.Adj.symm (G := G ⊔ F) h3)
  · intro h x y z h1 h2 h3
    exact h ⟨x, y, z, ⟨x.2, y.2, z.2⟩, h1, h2, SimpleGraph.Adj.symm (G := G ⊔ F) h3⟩

theorem complete_cap_iff {G F : SimpleGraph V} {D : Finset V} {b : ℕ} :
    Cap (complete G F D) b ↔ Hit (· ∉ D) G.Adj F.Adj (b + 1) := by
  classical
  rw [hit_iff_card_lt]
  constructor
  · intro h A hS hA
    have := h (A.subtype (· ∉ D)) fun x hx y hy hxy =>
      hA x (mem_subtype.1 hx) y (mem_subtype.1 hy) hxy
    rw [card_subtype, filter_true_of_mem hS] at this
    omega
  · intro h A hA
    have := h (A.map (Function.Embedding.subtype _)) (fun x hx => by
      obtain ⟨u, -, rfl⟩ := mem_map.1 hx
      exact u.2) (fun x hx y hy => by
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
      exact hA u hu v hv)
    rw [card_map] at this
    omega

/-- **The certificate is exact.** -/
theorem mixedCert_iff {G F : SimpleGraph V} {D : Finset V} {b : ℕ} :
    MixedCert G F D (b + 1) ↔ TF (complete G F D) ∧ Cap (complete G F D) b := by
  rw [complete_tf_iff, complete_cap_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- `D` has some valid insertion iff `G - D` is a spanning subgraph of a triangle-free graph with
independence number at most `b`. -/
theorem exists_insertion_iff {G : SimpleGraph V} {D : Finset V} {b : ℕ} :
    (∃ F, MixedCert G F D (b + 1)) ↔
      ∃ K : SimpleGraph {v // v ∉ D}, G.comap Subtype.val ≤ K ∧ TF K ∧ Cap K b := by
  constructor
  · rintro ⟨F, h⟩
    exact ⟨complete G F D, fun x y h => Or.inl h, mixedCert_iff.1 h⟩
  · rintro ⟨K, hK, h1, h2⟩
    have h : complete G (K.map (Function.Embedding.subtype _)) D = K := by
      ext x y
      change G.Adj x y ∨ (K.map (Function.Embedding.subtype _)).Adj x y ↔ K.Adj x y
      rw [SimpleGraph.map_adj]
      constructor
      · rintro (h | ⟨u, v, h, hu, hv⟩)
        · exact hK h
        · rwa [← Subtype.ext hu, ← Subtype.ext hv]
      · exact fun h => Or.inr ⟨x, y, h, rfl, rfl⟩
    exact ⟨K.map (Function.Embedding.subtype _), mixedCert_iff.2 (by rw [h]; exact ⟨h1, h2⟩)⟩

/-! ## Matching insertions and ordinary blockers -/

/-- **Matching insertion**: safety is containment of common neighbours in `D`. -/
theorem matching_cert_iff {G F : SimpleGraph V} (hG : TF G) {D : Finset V} {t : ℕ}
    (hM : Matching (· ∉ D) F.Adj) : MixedCert G F D t ↔
      (∀ x y, x ∉ D → y ∉ D → F.Adj x y → ∀ z, G.Adj x z → G.Adj y z → z ∈ D) ∧
        Hit (· ∉ D) G.Adj F.Adj t := by
  have h := matching_safe_iff (S := (· ∉ D)) (fun _ _ h => G.symm.symm _ _ h)
    (fun _ _ h => F.symm.symm _ _ h) (fun x => SimpleGraph.irrefl G)
    (fun x => SimpleGraph.irrefl F) hM (not_tri_of_tf hG _)
  simp only [not_not] at h
  exact ⟨fun h' => ⟨h.1 h'.1, h'.2⟩, fun h' => ⟨h.2 h'.1, h'.2⟩⟩

/-- **Empty insertion = ordinary blocker** of the independent `t`-sets. -/
theorem empty_cert_iff {G : SimpleGraph V} (hG : TF G) {D : Finset V} {t : ℕ} :
    MixedCert G ⊥ D t ↔ ∀ I, Indep G I → I.card = t → ¬ Disjoint I D := by
  have h1 : ¬ Tri (· ∉ D) (join G.Adj (⊥ : SimpleGraph V).Adj) := by
    rintro ⟨x, y, z, -, h1 | h1, h2 | h2, h3 | h3⟩ <;>
      first
        | exact hG x y z h1 h2 h3.symm
        | exact h1.elim
        | exact h2.elim
        | exact h3.elim
  have h2 : Hit (· ∉ D) G.Adj (⊥ : SimpleGraph V).Adj t ↔
      ∀ A : Finset V, Ind G.Adj A → A.card = t → ∃ x ∈ A, ¬ x ∉ D := hit_empty_iff
  constructor
  · intro h I hI hc hd
    obtain ⟨x, hx, hxD⟩ := h2.1 h.hit I hI hc
    exact hxD (Finset.disjoint_left.1 hd hx)
  · intro h
    refine ⟨h1, h2.2 fun A hA hc => ?_⟩
    obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.1 (h A hA hc)
    exact ⟨x, hx, fun h => h hxD⟩

/-- On a critical graph the empty insertion is `Exchange.Blocks`. -/
theorem empty_cert_iff_blocks [Fintype V] {G : SimpleGraph V} (hG : TF G) {k : ℕ} (hk : 1 ≤ k)
    (hC : Cap G k) (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) {D : Finset V} :
    MixedCert G ⊥ D k ↔ Blocks G D := by
  rw [empty_cert_iff hG]
  constructor
  · intro h S hS
    obtain ⟨x, hx, hxD⟩ := Finset.not_disjoint_iff.1
      (h S hS.1 ((critical_isMax hk hG hC hn hS.1).1 hS))
    exact ⟨x, hxD, hx⟩
  · intro h I hI hc hd
    obtain ⟨x, hxD, hx⟩ := h I ((critical_isMax hk hG hC hn hI).2 hc)
    exact Finset.disjoint_left.1 hd hx hxD

/-! ## Ramsey inequality -/

/-- Survivors number fewer than `R(3,b+1)`. The host itself need not be triangle-free. -/
theorem survivor_lt [Fintype V] {G F : SimpleGraph V} {D : Finset V} {b : ℕ}
    (h : MixedCert G F D (b + 1)) : Fintype.card V < classicalRamsey 3 (b + 1) + D.card := by
  classical
  obtain ⟨h1, h2⟩ := mixedCert_iff.1 h
  have h3 := card_lt_ramsey h1 h2
  have h4 := Fintype.card_subtype_compl (fun v => v ∈ D)
  rw [Fintype.card_coe] at h4
  have h5 := D.card_le_univ
  omega

/-- **Mixed gap inequality**, `R(3,k+1) - R(3,k) ≤ |D|`. -/
theorem mixed_gap [Fintype V] {G F : SimpleGraph V} {D : Finset V} {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (k + 1)) (h : MixedCert G F D k) :
    classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + D.card := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have := survivor_lt h
  omega

/-- **Equality case.** A certificate of exactly gap size leaves a critical graph one step down. -/
theorem complete_critical [Fintype V] {G F : SimpleGraph V} {D : Finset V} {b : ℕ}
    [Fintype {v // v ∉ D}] (hn : Fintype.card V + 1 = classicalRamsey 3 (b + 2))
    (h : MixedCert G F D (b + 1))
    (hD : classicalRamsey 3 (b + 2) = classicalRamsey 3 (b + 1) + D.card) :
    TF (complete G F D) ∧ Cap (complete G F D) b ∧
      Fintype.card {v // v ∉ D} + 1 = classicalRamsey 3 (b + 1) := by
  classical
  obtain ⟨h1, h2⟩ := mixedCert_iff.1 h
  have h4 := Fintype.card_subtype_compl (fun v => v ∈ D)
  rw [Fintype.card_coe] at h4
  have h5 := D.card_le_univ
  have h6 : Fintype.card {v // v ∉ D} = Fintype.card V - D.card := by
    rw [← h4]
  exact ⟨h1, h2, by omega⟩

/-! ## Limits of certificates on arbitrary triangle-free hosts -/

/-- **Completeness for unrestricted hosts.** Some triangle-free host of order `R(3,k+1) - 1` has an
ordinary blocker with at most `m` vertices iff the gap is at most `m`. The host is a critical
graph for `k` plus isolated vertices, so nothing is gained. -/
theorem blocker_complete {k m : ℕ} (hk : 1 ≤ k) :
    (∃ L : UpperWitness k, L.T.card ≤ m) ↔
      classicalRamsey 3 (k + 1) ≤ classicalRamsey 3 k + m := by
  classical
  constructor
  · rintro ⟨L, hL⟩
    have := L.gap hk
    omega
  · intro hgap
    obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
    obtain ⟨n₀, K, hK, hKc, hn₀⟩ := exists_critical b
    obtain ⟨n, -, -, -, hn⟩ := exists_critical (b + 1)
    have hmono := ramsey_mono b
    rw [show b + 2 = b + 1 + 1 from rfl] at hmono
    let f : Fin n₀ ↪ Fin n := (Fin.castLEEmb (by omega))
    have hT : (univ \ univ.map f : Finset (Fin n)).card = n - n₀ := by
      rw [card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ, Fintype.card_fin,
        Fintype.card_fin]
    refine ⟨⟨n, K.map f, univ \ univ.map f, hn, ?_, ?_⟩, ?_⟩
    · intro x y z h1 h2 h3
      rw [SimpleGraph.map_adj] at h1 h2 h3
      obtain ⟨u, v, h1, rfl, rfl⟩ := h1
      obtain ⟨v', w, h2, hv, rfl⟩ := h2
      obtain ⟨u', w', h3, hu, hw⟩ := h3
      rw [f.injective hv] at h2
      rw [f.injective hu, f.injective hw] at h3
      exact hK u v w h1 h2 h3
    · intro I hI hc hd
      have h1 : (univ.filter fun x => f x ∈ I).map f = I := by
        ext y
        simp only [mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro hy
          have := Finset.disjoint_left.1 hd hy
          simp only [Finset.mem_sdiff, mem_univ, true_and, not_not, mem_map] at this
          obtain ⟨x, rfl⟩ := this
          exact ⟨x, hy, rfl⟩
      have h2 := hKc (univ.filter fun x => f x ∈ I) fun x hx y hy hxy =>
        hI _ (mem_filter.1 hx).2 _ (mem_filter.1 hy).2 (by
          rw [SimpleGraph.map_adj]
          exact ⟨x, y, hxy, rfl, rfl⟩)
      rw [← card_map f, h1] at h2
      omega
    · change (univ \ univ.map f : Finset (Fin n)).card ≤ m
      omega

/-- **The upper frontier field is a restatement of part ii**, not a weaker or stronger obligation. -/
theorem smallTransversal_iff_partII : G_EVENTUAL_SMALL_TRANSVERSAL ↔ ErdosPartII := by
  refine ⟨partII_of_frontier, fun h ε hε => ?_⟩
  filter_upwards [partII_iff.1 h ε hε, eventually_ge_atTop 1] with k hk hk1
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  have hmono := ramsey_mono b
  obtain ⟨L, hL⟩ := (blocker_complete (k := b + 1)
    (m := classicalRamsey 3 (b + 2) - classicalRamsey 3 (b + 1)) hk1).2 (by
      rw [show b + 1 + 1 = b + 2 from rfl]; omega)
  refine ⟨L, ?_⟩
  have h1 : (L.T.card : ℝ) + classicalRamsey 3 (b + 1) ≤ classicalRamsey 3 (b + 2) := by
    exact_mod_cast (show L.T.card + classicalRamsey 3 (b + 1) ≤ classicalRamsey 3 (b + 2) by omega)
  rw [show b + 1 + 1 = b + 2 from rfl] at hk
  linarith

/-- Mixed certificates of size `o(k)` on *Ramsey* hosts. Open; not inhabited here. -/
def G_SMALL_COMPLETION : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∃ (n : ℕ) (G F : SimpleGraph (Fin n)) (D : Finset (Fin n)),
    n + 1 = classicalRamsey 3 (k + 1) ∧ TF G ∧ Cap G k ∧ MixedCert G F D k ∧ (D.card : ℝ) ≤ ε * k

/-- Conditional bridge. -/
theorem partII_of_completion (h : G_SMALL_COMPLETION) : ErdosPartII := by
  refine partII_iff.2 fun ε hε => ?_
  filter_upwards [h ε hε, eventually_ge_atTop 1] with k hk hk1
  obtain ⟨n, G, F, D, hn, -, -, hM, hD⟩ := hk
  have : (classicalRamsey 3 (k + 1) : ℝ) ≤ classicalRamsey 3 k + D.card := by
    exact_mod_cast mixed_gap hk1 (by simpa using hn) hM
  linarith

/-- Ordinary small blockers on Ramsey hosts are the case `F = ⊥`. -/
theorem completion_of_exchange (h : G_SMALL_EXCHANGE_BLOCKER) : G_SMALL_COMPLETION := by
  intro ε hε
  filter_upwards [h ε hε, eventually_ge_atTop 1] with k hk hk1
  obtain ⟨n, G, A, T, hn, hG, hC, hA, hT, hB⟩ := hk
  exact ⟨n, G, ⊥, T, hn, hG, hC, (empty_cert_iff_blocks hG hk1 hC (by simpa using hn)).2
    ((blocks_iff hA).2 hB), hT⟩

/-! ## Kernel-checkable searches on bit masks -/

/-- No independent set of size `t` inside `vs` avoiding `forb`; `nb v` is the neighbour mask. -/
def noInd (nb : ℕ → ℕ) : List ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | [], _, _ + 1 => true
  | v :: vs, forb, t + 1 =>
    noInd nb vs forb (t + 1) && (forb.testBit v || noInd nb vs (forb ||| nb v) t)

theorem noInd_sound {n : ℕ} {G : SimpleGraph (Fin n)} {nb : ℕ → ℕ}
    (hnb : ∀ x y : Fin n, (nb x).testBit y = true → G.Adj x y) :
    ∀ (vs : List ℕ) (forb t : ℕ), noInd nb vs forb t = true → ∀ A : Finset (Fin n),
      (∀ x ∈ A, x.val ∈ vs) → (∀ x ∈ A, forb.testBit x = false) → Indep G A → A.card ≠ t := by
  intro vs
  induction vs with
  | nil =>
    intro forb t h A hA _ _ hc
    cases t with
    | zero => simp [noInd] at h
    | succ t =>
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < A.card by omega)
      simpa using hA x hx
  | cons v vs ih =>
    intro forb t h A hA hf hi hc
    cases t with
    | zero => simp [noInd] at h
    | succ t =>
      simp only [noInd, Bool.and_eq_true, Bool.or_eq_true] at h
      by_cases hv : ∃ x ∈ A, x.val = v
      · obtain ⟨x, hx, rfl⟩ := hv
        rcases h.2 with h' | h'
        · rw [hf x hx] at h'
          exact absurd h' (by decide)
        refine ih _ _ h' (A.erase x) (fun y hy => ?_) (fun y hy => ?_)
          (fun a ha b hb => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
          (by rw [card_erase_of_mem hx, hc]; rfl)
        · rcases List.mem_cons.1 (hA y (mem_of_mem_erase hy)) with h1 | h1
          · exact absurd (Fin.ext h1) (ne_of_mem_erase hy)
          · exact h1
        · rw [Nat.testBit_or, hf y (mem_of_mem_erase hy), Bool.false_or]
          by_contra h1
          exact hi x hx y (mem_of_mem_erase hy) (hnb x y (by simpa using h1))
      · refine ih _ _ h.1 A (fun y hy => ?_) hf hi hc
        rcases List.mem_cons.1 (hA y hy) with h1 | h1
        · exact absurd ⟨y, hy, h1⟩ hv
        · exact h1

/-- Every `d` further vertices leave a member of `L` untouched, given that `T` is already chosen.
`E` records vertices whose choice has been ruled out earlier in the search. -/
def allMiss (n : ℕ) (L : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, T, _ => L.any fun s => s &&& T == 0
  | d + 1, T, E => match L.find? fun s => s &&& T == 0 with
    | none => false
    | some s => (List.range n).all fun b =>
        !s.testBit b || E.testBit b || allMiss n L d (T ||| 2 ^ b) (E ||| s % 2 ^ b)

theorem and_eq_zero {s T : ℕ} (h : (s &&& T) = 0) (i : ℕ) (hs : s.testBit i = true) :
    T.testBit i = false := by
  have := congrArg (fun m => m.testBit i) h
  simpa [Nat.testBit_and, hs] using this

theorem allMiss_sound {n : ℕ} {L : List ℕ} : ∀ (d T E : ℕ), allMiss n L d T E = true →
    ∀ X : Finset (Fin n), X.card ≤ d → (∀ x ∈ X, E.testBit x = false) →
      ∃ s ∈ L, (∀ i, s.testBit i = true → T.testBit i = false) ∧
        ∀ x ∈ X, s.testBit x = false := by
  intro d
  induction d with
  | zero =>
    intro T E h X hX _
    obtain ⟨s, hs, h1⟩ := List.any_eq_true.1 h
    refine ⟨s, hs, and_eq_zero (by simpa using h1), fun x hx => ?_⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hX)] at hx
    exact absurd hx (notMem_empty x)
  | succ d ih =>
    intro T E h X hX hE
    rw [allMiss] at h
    split at h
    · exact absurd h (by decide)
    · rename_i s hs
      by_cases hne : (X.filter fun x : Fin n => s.testBit x = true).Nonempty
      · have hmem := min'_mem _ hne
        set x := (X.filter fun x : Fin n => s.testBit x = true).min' hne with hxdef
        obtain ⟨hx, hsx⟩ := mem_filter.1 hmem
        have h1 := List.all_eq_true.1 h x.val (List.mem_range.2 x.2)
        rw [hsx, hE x hx, Bool.not_true, Bool.false_or, Bool.false_or] at h1
        obtain ⟨r, hr, h2, h3⟩ := ih _ _ h1 (X.erase x) (by
          have := card_erase_of_mem hx
          omega) (by
          intro y hy
          rw [Nat.testBit_or, hE y (mem_of_mem_erase hy), Bool.false_or, Nat.testBit_mod_two_pow]
          by_contra h4
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h4
          have hy' : y ∈ X.filter fun x : Fin n => s.testBit x = true :=
            mem_filter.2 ⟨mem_of_mem_erase hy, h4.2⟩
          have := min'_le _ y hy'
          rw [← hxdef, Fin.le_def] at this
          omega)
        refine ⟨r, hr, fun i hi => ?_, fun y hy => ?_⟩
        · have := h2 i hi
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
          exact this.1
        · by_cases hyx : y = x
          · rw [hyx]
            by_contra h4
            have := h2 x (by simpa using h4)
            rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true] at this
            exact absurd this (by decide)
          · exact h3 y (mem_erase.2 ⟨hyx, hy⟩)
      · refine ⟨s, List.mem_of_find?_eq_some hs, and_eq_zero (by simpa using List.find?_some hs),
          fun x hx' => ?_⟩
        by_contra h4
        exact hne ⟨x, mem_filter.2 ⟨hx', by simpa using h4⟩⟩

/-- Graph given by symmetric loopless neighbour masks. -/
def ofMasks (n : ℕ) (m : ℕ → ℕ) (hs : ∀ x y : Fin n, (m x).testBit y = (m y).testBit x)
    (hl : ∀ x : Fin n, (m x).testBit x = false) : SimpleGraph (Fin n) where
  Adj x y := (m x).testBit y = true
  symm := ⟨fun x y h => (hs y x).trans h⟩
  loopless := ⟨fun x h => Bool.false_ne_true ((hl x).symm.trans h)⟩

theorem ofMasks_tf {n : ℕ} {m : ℕ → ℕ} {hs hl}
    (h : ∀ x y : Fin n, (m x).testBit y = true → (m x &&& m y) = 0) : TF (ofMasks n m hs hl) :=
  fun x y z h1 h2 h3 => Bool.false_ne_true ((and_eq_zero (h x y h1) z h3).symm.trans h2)

end Erdos544.Mixed
