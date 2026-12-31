import Erdos544.RamseyExtensionProfile
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Host-realizable deficit profiles

`G` is a retained exterior graph on `B`, `H` a finite gadget on `X`, `C : B → X → Prop` an
arbitrary cross-incidence (so ports may be split freely). For an exterior independent set `I`,
`avail C I` is the set of gadget vertices with no neighbour in `I`; the *profile* of `I` is
`(avail C I, a - |I|)`. Everything is about profiles that really occur in the host.

`classicalRamsey` is the one of `Erdos544.RamseyExtensionProfile`, itself a textual copy of the
Formal Conjectures definition; it is not imported from that package.
-/

namespace Erdos544.Deficit

open Finset SimpleGraph Erdos544.Ext

variable {B X V : Type*}

/-- A profile: available gadget vertices and independence deficit. -/
abbrev Profile (X : Type*) := Finset X × ℕ

section profiles
variable [Fintype X]

open Classical in
/-- Gadget vertices with no neighbour in `I`. -/
noncomputable def avail (C : B → X → Prop) (I : Finset B) : Finset X :=
  univ.filter fun x => ∀ b ∈ I, ¬ C b x

@[simp] theorem mem_avail {C : B → X → Prop} {I : Finset B} {x : X} :
    x ∈ avail C I ↔ ∀ b ∈ I, ¬ C b x := by simp [avail]

/-- The profile of an exterior set. -/
noncomputable def profile (C : B → X → Prop) (a : ℕ) (I : Finset B) : Profile X :=
  (avail C I, a - I.card)

/-- `p` occurs for some exterior independent set. -/
def Realizable (G : SimpleGraph B) (C : B → X → Prop) (a : ℕ) (p : Profile X) : Prop :=
  ∃ I, Indep G I ∧ profile C a I = p

end profiles

/-- `α(H[p.1]) ≤ p.2 + s`. -/
def Good (H : SimpleGraph X) (s : ℕ) (p : Profile X) : Prop :=
  ∀ J ⊆ p.1, Indep H J → J.card ≤ p.2 + s

/-- `p` is the stronger obligation: more available vertices, no larger deficit. -/
def Dominates (p q : Profile X) : Prop := q.1 ⊆ p.1 ∧ p.2 ≤ q.2

theorem Dominates.refl (p : Profile X) : Dominates p p := ⟨Subset.rfl, le_rfl⟩

theorem Dominates.trans {p q r : Profile X} (h : Dominates p q) (h' : Dominates q r) :
    Dominates p r := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

theorem Good.mono {H : SimpleGraph X} {s : ℕ} {p q : Profile X} (hpq : Dominates p q)
    (hp : Good H s p) : Good H s q := fun J hJ hi =>
  (hp J (hJ.trans hpq.1) hi).trans (Nat.add_le_add_right hpq.2 s)

section iff
variable [Fintype X] {G : SimpleGraph B} {H : SimpleGraph X} {C : B → X → Prop} {a s : ℕ}

/-- **Exact criterion.** Only profiles realized by exterior independent sets are tested.
`Cap G a` is needed because deficits are truncated differences. -/
theorem cap_iff_realizable (hG : Cap G a) :
    Cap (ext G H C) (a + s) ↔ ∀ p, Realizable G C a p → Good H s p := by
  rw [cap_ext_iff]
  constructor
  · rintro h _ ⟨I, hI, rfl⟩ J hJ hi
    have h1 := h I J hI hi fun b hb x hx => mem_avail.1 (hJ hx) b hb
    have h2 := hG I hI
    simp only [profile]
    omega
  · intro h I J hI hJ hc
    have h1 := h _ ⟨I, hI, rfl⟩ J (fun x hx => mem_avail.2 fun b hb => hc b hb x hx) hJ
    have h2 := hG I hI
    simp only [profile] at h1
    omega

/-- **Dominance compression, soundness.** Members of `D` need not be realizable. -/
theorem cap_of_cover (hG : Cap G a) (D : Set (Profile X))
    (hD : ∀ I, Indep G I → ∃ p ∈ D, Dominates p (profile C a I))
    (h : ∀ p ∈ D, Good H s p) : Cap (ext G H C) (a + s) := by
  rw [cap_iff_realizable hG]
  rintro _ ⟨I, hI, rfl⟩
  obtain ⟨p, hp, hd⟩ := hD I hI
  exact (h p hp).mono hd

/-- **Dominance compression, exact form**, when the representatives are realizable. -/
theorem cap_iff_cover (hG : Cap G a) (D : Set (Profile X))
    (hD : ∀ I, Indep G I → ∃ p ∈ D, Dominates p (profile C a I))
    (hR : ∀ p ∈ D, Realizable G C a p) :
    Cap (ext G H C) (a + s) ↔ ∀ p ∈ D, Good H s p :=
  ⟨fun h p hp => (cap_iff_realizable hG).1 h p (hR p hp), cap_of_cover hG D hD⟩

end iff

/-- **Triangle-freeness, separate from independence.** Cross-neighbourhoods are independent on
both sides; no other condition on the ports. -/
theorem join_tf {G : SimpleGraph B} {H : SimpleGraph X} {C : B → X → Prop} (hG : TF G) (hH : TF H)
    (h1 : ∀ x b b', C b x → C b' x → ¬ G.Adj b b')
    (h2 : ∀ b x y, C b x → C b y → ¬ H.Adj x y) : TF (ext G H C) :=
  (ext_tf_iff G H C).2 ⟨hG, hH, h1, h2⟩

/-! ## Patch replacement in a host -/

section patch
variable {ι : Type*}

/-- The vertices outside a patch. -/
abbrev Outside (u : ι ↪ V) := {v : V // v ∉ Set.range u}

/-- The exterior graph. -/
abbrev exterior (G : SimpleGraph V) (u : ι ↪ V) : SimpleGraph (Outside u) :=
  G.comap Subtype.val

theorem exterior_tf {G : SimpleGraph V} (h : TF G) (u : ι ↪ V) : TF (exterior G u) := h.comap _

theorem exterior_cap {G : SimpleGraph V} {a : ℕ} (h : Cap G a) (u : ι ↪ V) :
    Cap (exterior G u) a := h.comap ⟨Subtype.val, Subtype.val_injective⟩

/-- Deficit lower bound: an independent part `S` of the patch without neighbours in `I`. -/
theorem deficit_ge {G : SimpleGraph V} {a : ℕ} (hC : Cap G a) (u : ι ↪ V)
    {I : Finset (Outside u)} (hI : Indep (exterior G u) I) {S : Finset ι}
    (hS : ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj (u i) (u j))
    (hSI : ∀ i ∈ S, ∀ b ∈ I, ¬ G.Adj (u i) b.1) : I.card + S.card ≤ a := by
  classical
  have hd : Disjoint (I.map ⟨Subtype.val, Subtype.val_injective⟩) (S.map u) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, -, rfl⟩ := mem_map.1 hx
    obtain ⟨i, -, hi⟩ := mem_map.1 hx'
    exact v.2 ⟨i, hi⟩
  have := hC _ (indep_union (A := I.map ⟨Subtype.val, Subtype.val_injective⟩) (B := S.map u)
    (by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
      exact hI p hp q hq)
    (by
      intro x hx y hy
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
      exact hS p hp q hq)
    (by
      intro x hx y hy h
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_map.1 hy
      exact hSI q hq p hp h.symm))
  rwa [card_union_of_disjoint hd, card_map, card_map] at this

/-- **Ramsey transfer.** -/
theorem ramsey_transfer [Fintype V] [Fintype X] [Fintype ι] {G : SimpleGraph V}
    {H : SimpleGraph X} {a s : ℕ} (hT : TF G) (hC : Cap G a) (u : ι ↪ V)
    (C : Outside u → X → Prop) (hH : TF H)
    (h1 : ∀ x b b', C b x → C b' x → ¬ G.Adj b.1 b'.1)
    (h2 : ∀ b x y, C b x → C b y → ¬ H.Adj x y)
    (h : ∀ p, Realizable (exterior G u) C a p → Good H s p) :
    Fintype.card V + Fintype.card X < classicalRamsey 3 (a + s + 1) + Fintype.card ι := by
  classical
  have h3 := card_lt_ramsey (join_tf (exterior_tf hT u) hH h1 h2)
    ((cap_iff_realizable (exterior_cap hC u)).2 h)
  rw [Fintype.card_sum] at h3
  have e : V ≃ Outside u ⊕ ι := (Equiv.sumCompl (fun v : V => v ∉ Set.range u)).symm.trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.subtypeEquivRight (fun v => not_not)).trans
        (Equiv.ofInjective u u.injective).symm))
  rw [Fintype.card_congr e, Fintype.card_sum]
  omega

end patch

/-! ## Application: the good-triple claw rule, two steps, gain nine -/

/-- Three neighbours of `v` with no second common neighbour, pairwise. -/
structure GoodTriple (G : SimpleGraph V) (v x y z : V) : Prop where
  hx : G.Adj v x
  hy : G.Adj v y
  hz : G.Adj v z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  cxy : ∀ w, G.Adj x w → G.Adj y w → w = v
  cxz : ∀ w, G.Adj x w → G.Adj z w → w = v
  cyz : ∀ w, G.Adj y w → G.Adj z w → w = v

def clawQ9 : SimpleGraph (Fin 13) := ofEdges
  [(0, 3), (0, 5), (0, 11), (1, 3), (1, 5), (1, 8), (1, 11), (2, 5), (2, 6), (2, 11), (2, 12),
   (3, 6), (3, 7), (3, 12), (4, 6), (4, 8), (4, 9), (4, 10), (4, 11), (5, 9), (7, 8), (7, 10),
   (9, 12), (10, 12)]

instance : DecidableRel clawQ9.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

/-- The pairwise disjoint ports: vertex `x` is attached to the old neighbours of `port x`. -/
def port : Fin 13 → Option (Fin 4) :=
  ![some 2, some 1, some 0, some 0, some 0, none, some 1, some 3, some 2, some 3, some 1,
    some 3, some 2]

/-- Enumerate the independent sublists of a list, testing `P` on each. -/
def chk {n : ℕ} (adj : Fin n → Fin n → Bool) (P : List (Fin n) → Bool) :
    List (Fin n) → List (Fin n) → Bool
  | [], J => P J
  | v :: L, J => chk adj P L J && (J.any (adj v) || chk adj P L (v :: J))

theorem chk_sound {n : ℕ} {adj : Fin n → Fin n → Bool} {P : List (Fin n) → Bool}
    (p : Fin n → Bool) : ∀ (L J : List (Fin n)), chk adj P L J = true →
      (∀ x ∈ L, p x = true → ∀ y ∈ J, adj x y = false) →
      (∀ x ∈ L, p x = true → ∀ y ∈ L, p y = true → adj x y = false) →
      P ((L.filter p).reverse ++ J) = true := by
  intro L
  induction L with
  | nil => intro J h _ _; simpa [chk] using h
  | cons v L ih =>
    intro J h h1 h2
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases hv : p v = true
    · have hJ : J.any (adj v) = false := by
        rw [List.any_eq_false]
        intro y hy
        rw [h1 v (by simp) hv y hy]; simp
      have h' : chk adj P L (v :: J) = true := by
        rcases h.2 with h3 | h3
        · rw [hJ] at h3; exact absurd h3 (by simp)
        · exact h3
      have := ih (v :: J) h' (by
        intro x hx hpx y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact h2 x (List.mem_cons_of_mem _ hx) hpx _ (by simp) hv
        · exact h1 x (List.mem_cons_of_mem _ hx) hpx y hy)
        (fun x hx hpx y hy hpy => h2 x (List.mem_cons_of_mem _ hx) hpx y
          (List.mem_cons_of_mem _ hy) hpy)
      simpa [List.filter_cons, hv] using this
    · have := ih J h.1 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx hpx y hy hpy => h2 x (List.mem_cons_of_mem _ hx) hpx y
          (List.mem_cons_of_mem _ hy) hpy)
      simpa [List.filter_cons, hv] using this

def clawS : List (Finset (Fin 4)) := [∅, {0}, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}]

def clawTest (J : List (Fin 13)) : Bool :=
  clawS.any fun S => decide (J.length ≤ S.card + 2) &&
    decide (∀ i ∈ S, J.any (fun x => decide (port x = some i)) = true)

theorem clawQ9_chk : chk (fun x y => decide (clawQ9.Adj x y)) clawTest
    (List.finRange 13) [] = true := by decide +kernel

/-- Every independent set of the gadget is paid for by an independent part of the claw. -/
theorem clawQ9_pay (J : Finset (Fin 13)) (hJ : Indep clawQ9 J) :
    ∃ S ∈ clawS, J.card ≤ S.card + 2 ∧ ∀ i ∈ S, ∃ x ∈ J, port x = some i := by
  have h := chk_sound (fun x => decide (x ∈ J)) (List.finRange 13) [] clawQ9_chk (by simp)
    (fun x _ hx y _ hy => by simpa using hJ x (by simpa using hx) y (by simpa using hy))
  have hc : ((List.finRange 13).filter (fun x => decide (x ∈ J))).length = J.card := by
    have h1 : ((List.finRange 13).filter (fun x => decide (x ∈ J))).toFinset = J := by
      ext x; simp
    have h2 := List.toFinset_card_of_nodup
      ((List.nodup_finRange 13).filter (fun x => decide (x ∈ J)))
    rw [h1] at h2; exact h2.symm
  simp only [clawTest, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.append_nil,
    List.length_reverse, hc] at h
  obtain ⟨S, hS, h1, h2⟩ := h
  refine ⟨S, hS, h1, fun i hi => ?_⟩
  obtain ⟨x, hx, hp⟩ := h2 i hi
  exact ⟨x, by simpa using hx, hp⟩

/-- **Good-triple rule.** If a triangle-free `G` with `α ≤ a` has three neighbours of a vertex
with no second common neighbour pairwise, then `|G| + 9 < R(3, a+3)`. -/
theorem two_step_nine_of_goodTriple {n a : ℕ} {G : SimpleGraph (Fin n)} (hT : TF G) (hC : Cap G a)
    {v x y z : Fin n} (g : GoodTriple G v x y z) : n + 9 < classicalRamsey 3 (a + 3) := by
  let f : Fin 4 → Fin n := ![v, x, y, z]
  have leaf : ∀ i, i ≠ 0 → G.Adj v (f i) := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact g.hx
    · exact g.hy
    · exact g.hz
  have cn : ∀ i j, i ≠ 0 → j ≠ 0 → i ≠ j → ∀ w, G.Adj (f i) w → G.Adj (f j) w → w = v := by
    intro i j hi hj hij w h1 h2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hi
      | exact absurd rfl hj
      | exact absurd rfl hij
      | exact g.cxy w h1 h2
      | exact g.cxy w h2 h1
      | exact g.cxz w h1 h2
      | exact g.cxz w h2 h1
      | exact g.cyz w h1 h2
      | exact g.cyz w h2 h1
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    by_cases hi : i = 0
    · subst hi; exact (leaf j (Ne.symm hne)).ne hij
    by_cases hj : j = 0
    · subst hj; exact (leaf i hi).ne hij.symm
    fin_cases i <;> fin_cases j <;> first
      | exact hi rfl
      | exact hj rfl
      | exact hne rfl
      | exact g.xy hij
      | exact g.xy hij.symm
      | exact g.xz hij
      | exact g.xz hij.symm
      | exact g.yz hij
      | exact g.yz hij.symm
  have hind : ∀ i j, i ≠ 0 → j ≠ 0 → ¬ G.Adj (f i) (f j) := fun i j hi hj h =>
    hT _ _ _ (leaf i hi) h (leaf j hj)
  let u : Fin 4 ↪ Fin n := ⟨f, inj⟩
  let C : Outside u → Fin 13 → Prop := fun b q => ∃ i, port q = some i ∧ G.Adj (f i) b.1
  -- an outside vertex sees at most one claw vertex
  have one : ∀ (b : Outside u) i j, G.Adj (f i) b.1 → G.Adj (f j) b.1 → i = j := by
    intro b i j h1 h2
    by_contra hne
    by_cases hi : i = 0
    · subst hi; exact hT _ _ _ (leaf j (Ne.symm hne)) h2 h1
    by_cases hj : j = 0
    · subst hj; exact hT _ _ _ (leaf i hi) h1 h2
    exact b.2 ⟨0, (cn i j hi hj hne _ h1 h2).symm⟩
  have hport : ∀ p q : Fin 13, ∀ i, port p = some i → port q = some i → ¬ clawQ9.Adj p q := by
    unfold clawQ9; decide +kernel
  have key := ramsey_transfer (s := 2) (H := clawQ9) hT hC u C (by unfold TF clawQ9; decide +kernel)
    (by
      rintro q b b' ⟨i, hi, h1⟩ ⟨j, hj, h2⟩ h3
      obtain rfl : i = j := by simpa [hi] using hj
      exact hT _ _ _ h1 h3 h2)
    (by
      rintro b p q ⟨i, hi, h1⟩ ⟨j, hj, h2⟩ h3
      obtain rfl := one b i j h1 h2
      exact hport p q i hi hj h3)
    (by
      rintro _ ⟨I, hI, rfl⟩ J hJ hi
      obtain ⟨S, hS, h1, h2⟩ := clawQ9_pay J hi
      have hS0 : S = {0} ∨ (0 : Fin 4) ∉ S := by
        have : ∀ S ∈ clawS, S = {0} ∨ (0 : Fin 4) ∉ S := by unfold clawS; decide
        exact this S hS
      have := deficit_ge hC u hI (S := S) (by
          rcases hS0 with rfl | h0
          · intro i hi j hj
            rw [mem_singleton.1 hi, mem_singleton.1 hj]; exact SimpleGraph.irrefl _
          · exact fun i hi j hj => hind i j (fun h => h0 (h ▸ hi)) (fun h => h0 (h ▸ hj)))
        (by
          intro i hi b hb h
          obtain ⟨q, hq, hp⟩ := h2 i hi
          exact mem_avail.1 (hJ hq) b hb ⟨i, hp, h⟩)
      simp only [profile]
      omega)
  simp only [Fintype.card_fin] at key
  rw [show a + 2 + 1 = a + 3 from rfl] at key
  omega

/-! ## The residual obstruction -/

/-- If the two-step gain is at most eight, no critical graph has a good triple. -/
theorem no_goodTriple {n a : ℕ} {G : SimpleGraph (Fin n)} (hn : n + 1 = classicalRamsey 3 (a + 1))
    (hT : TF G) (hC : Cap G a) (hgap : classicalRamsey 3 (a + 3) ≤ classicalRamsey 3 (a + 1) + 8)
    (v x y z : Fin n) : ¬ GoodTriple G v x y z := fun g => by
  have := two_step_nine_of_goodTriple hT hC g
  omega

open Classical in
/-- Mantel's bound for a symmetric triangle-free relation on a finset (ordered pairs). -/
theorem mantel_rel (D : Finset V) (Q : V → V → Prop) (hs : ∀ x y, Q x y → Q y x)
    (ht : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, Q x y → Q y z → Q x z → False) :
    2 * ∑ x ∈ D, (D.filter (Q x)).card ≤ D.card ^ 2 := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmax⟩ := D.exists_max_image (fun x => (D.filter (Q x)).card) hne
  set S := D.filter (Q m) with hS
  have hSD : S ⊆ D := filter_subset _ _
  have e1 := sum_sdiff (f := fun x => (D.filter (Q x)).card) hSD
  have e2 : ∑ x ∈ S, (D.filter (Q x)).card ≤ ∑ z ∈ D \ S, (D.filter (Q z)).card := by
    have a1 : ∀ x ∈ S, (D.filter (Q x)).card = ((D \ S).filter (Q x)).card := by
      intro x hx
      congr 1
      ext z
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hz, hq⟩
        exact ⟨⟨hz, fun hzS => ht m hm x (hSD hx) z hz (mem_filter.1 hx).2 hq
          (mem_filter.1 hzS).2⟩, hq⟩
      · rintro ⟨⟨hz, -⟩, hq⟩; exact ⟨hz, hq⟩
    rw [sum_congr rfl a1]
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := D \ S) Q
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_le_sum fun z _ => card_le_card ?_
    intro x hx
    exact mem_filter.2 ⟨hSD (mem_filter.1 hx).1, hs _ _ (mem_filter.1 hx).2⟩
  have e3 : ∑ z ∈ D \ S, (D.filter (Q z)).card ≤ (D \ S).card * S.card := by
    have := sum_le_card_nsmul (D \ S) (fun z => (D.filter (Q z)).card) S.card
      (fun z hz => hmax z (mem_sdiff.1 hz).1)
    simpa using this
  have e4 := card_sdiff_add_card_eq_card hSD
  have e5 : 4 * ((D \ S).card * S.card) ≤ D.card ^ 2 := by
    rw [← e4]
    nlinarith [sq_nonneg (((D \ S).card : ℤ) - S.card), four_mul_le_sq_add (D \ S).card S.card]
  omega

/-- `x`, `y` have a common neighbour other than `v`: adjacency in the auxiliary graph `F_v`. -/
def Second (G : SimpleGraph V) (v x y : V) : Prop :=
  x ≠ y ∧ ∃ w, w ≠ v ∧ G.Adj x w ∧ G.Adj y w

open Classical in
/-- **Sharp residual inequality.** Without a good triple at `v`, the auxiliary graph `F_v` on any
set `D` of neighbours satisfies `d² ≤ 4 e(F_v) + 2 d`; the sum below equals `2 e(F_v)`. -/
theorem residual_edges {G : SimpleGraph V} {v : V} (h : ∀ x y z, ¬ GoodTriple G v x y z)
    (D : Finset V) (hD : ∀ x ∈ D, G.Adj v x) :
    D.card ^ 2 ≤ 2 * ∑ x ∈ D, (D.filter (Second G v x)).card + 2 * D.card := by
  let Q : V → V → Prop := fun x y => x ≠ y ∧ ¬ Second G v x y
  have sym : ∀ x y, Second G v x y → Second G v y x := fun x y ⟨h1, w, h2, h3, h4⟩ =>
    ⟨h1.symm, w, h2, h4, h3⟩
  have cn : ∀ x y, Q x y → ∀ w, G.Adj x w → G.Adj y w → w = v := fun x y hq w h1 h2 => by
    by_contra hw
    exact hq.2 ⟨hq.1, w, hw, h1, h2⟩
  have hM0 := mantel_rel D Q (fun x y hq => ⟨hq.1.symm, fun h => hq.2 (sym _ _ h)⟩)
    (fun x hx y hy z hz h1 h2 h3 => h x y z
      ⟨hD x hx, hD y hy, hD z hz, h1.1, h3.1, h2.1, cn _ _ h1, cn _ _ h3, cn _ _ h2⟩)
  have hM : 2 * ∑ x ∈ D, (D.filter (Q x)).card ≤ D.card ^ 2 := by convert hM0
  have split : ∀ x ∈ D, D.card = (D.filter (Q x)).card + (D.filter (Second G v x)).card + 1 := by
    intro x hx
    have h1 := card_filter_add_card_filter_not (s := D.erase x) (Second G v x)
    have h2 : (D.erase x).filter (Second G v x) = D.filter (Second G v x) := by
      ext y; simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2⟩⟩
    have h3 : (D.erase x).filter (fun y => ¬ Second G v x y) = D.filter (Q x) := by
      ext y; simp only [mem_filter, mem_erase, Q]
      exact ⟨fun h => ⟨h.1.2, h.1.1.symm, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩⟩
    have h4 := card_erase_add_one hx
    rw [h2, h3] at h1
    omega
  have hsum : D.card * D.card = ∑ x ∈ D, (D.filter (Q x)).card +
      ∑ x ∈ D, (D.filter (Second G v x)).card + D.card := by
    calc D.card * D.card = ∑ _x ∈ D, D.card := by simp
      _ = ∑ x ∈ D, ((D.filter (Q x)).card + (D.filter (Second G v x)).card + 1) :=
          sum_congr rfl split
      _ = _ := by simp [sum_add_distrib]
  rw [pow_two] at hM ⊢
  omega

end Erdos544.Deficit
