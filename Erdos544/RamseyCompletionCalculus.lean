import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Completion calculus: restrict a relation to survivors, then insert edges

`G` is the old and `F` the inserted adjacency on one vertex type `V`; `S` is the survivor predicate.
Nothing here mentions Ramsey numbers. `V` may be infinite and no decidability is assumed. Symmetry
and looplessness are explicit hypotheses, used only where they are needed.
-/

namespace Erdos544.Completion

variable {V : Type*}

/-- Old or inserted. -/
def join (G F : V → V → Prop) (x y : V) : Prop := G x y ∨ F x y

/-- `A` spans no `R`-edge. -/
def Ind (R : V → V → Prop) (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ¬ R x y

/-- A cyclic triangle of `R` on survivors. -/
def Tri (S : V → Prop) (R : V → V → Prop) : Prop :=
  ∃ x y z, (S x ∧ S y ∧ S z) ∧ R x y ∧ R y z ∧ R z x

/-- A survivor triangle with two `G`-edges and one `F`-edge. -/
def Mixed (S : V → Prop) (G F : V → V → Prop) : Prop :=
  ∃ x y z, (S x ∧ S y ∧ S z) ∧ G x y ∧ G y z ∧ F z x

/-- Every surviving old independent `t`-set spans an inserted edge. -/
def Hit (S : V → Prop) (G F : V → V → Prop) (t : ℕ) : Prop :=
  ∀ A : Finset V, (∀ x ∈ A, S x) → Ind G A → A.card = t → ∃ x ∈ A, ∃ y ∈ A, F x y

/-- Inserted edges at a survivor are unique. -/
def Matching (S : V → Prop) (F : V → V → Prop) : Prop :=
  ∀ x y z, S x → S y → S z → F x y → F x z → y = z

variable {S : V → Prop} {G F : V → V → Prop}

/-! ## Independence -/

theorem ind_join_iff {A : Finset V} : Ind (join G F) A ↔ Ind G A ∧ Ind F A :=
  ⟨fun h => ⟨fun x hx y hy h' => h x hx y hy (.inl h'), fun x hx y hy h' => h x hx y hy (.inr h')⟩,
    fun h x hx y hy h' => h'.elim (h.1 x hx y hy) (h.2 x hx y hy)⟩

/-- **Exact threshold criterion.** -/
theorem hit_iff {t : ℕ} : Hit S G F t ↔
    ¬ ∃ A : Finset V, (∀ x ∈ A, S x) ∧ Ind (join G F) A ∧ A.card = t := by
  constructor
  · rintro h ⟨A, hS, hA, hc⟩
    obtain ⟨h1, h2⟩ := ind_join_iff.1 hA
    obtain ⟨x, hx, y, hy, hxy⟩ := h A hS h1 hc
    exact h2 x hx y hy hxy
  · intro h A hS hA hc
    by_contra hno
    exact h ⟨A, hS, ind_join_iff.2 ⟨hA, fun x hx y hy hxy => hno ⟨x, hx, y, hy, hxy⟩⟩, hc⟩

/-- The same as an upper bound on all surviving independent sets of the completion. -/
theorem hit_iff_card_lt {t : ℕ} : Hit S G F t ↔
    ∀ A : Finset V, (∀ x ∈ A, S x) → Ind (join G F) A → A.card < t := by
  rw [hit_iff]
  constructor
  · intro h A hS hA
    by_contra hlt
    obtain ⟨B, hB, hc⟩ := Finset.exists_subset_card_eq (not_lt.1 hlt)
    exact h ⟨B, fun x hx => hS x (hB hx), fun x hx y hy => hA x (hB hx) y (hB hy), hc⟩
  · rintro h ⟨A, hS, hA, hc⟩
    exact absurd hc (h A hS hA).ne

/-! ## Triangles -/

/-- **Exact triangle decomposition**: old-only, new-only, two old and one new, one old and two new.
The cases may overlap if `G` and `F` do. No symmetry is needed. -/
theorem tri_join_iff :
    Tri S (join G F) ↔ Tri S G ∨ Tri S F ∨ Mixed S G F ∨ Mixed S F G := by
  constructor
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, h1 | h1, h2 | h2, h3 | h3⟩
    · exact .inl ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    · exact .inr (.inr (.inl ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩))
    · exact .inr (.inr (.inl ⟨z, x, y, ⟨hz, hx, hy⟩, h3, h1, h2⟩))
    · exact .inr (.inr (.inr ⟨y, z, x, ⟨hy, hz, hx⟩, h2, h3, h1⟩))
    · exact .inr (.inr (.inl ⟨y, z, x, ⟨hy, hz, hx⟩, h2, h3, h1⟩))
    · exact .inr (.inr (.inr ⟨z, x, y, ⟨hz, hx, hy⟩, h3, h1, h2⟩))
    · exact .inr (.inr (.inr ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩))
    · exact .inr (.inl ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩)
  · rintro (⟨x, y, z, h, h1, h2, h3⟩ | ⟨x, y, z, h, h1, h2, h3⟩ | ⟨x, y, z, h, h1, h2, h3⟩ |
      ⟨x, y, z, h, h1, h2, h3⟩)
    · exact ⟨x, y, z, h, .inl h1, .inl h2, .inl h3⟩
    · exact ⟨x, y, z, h, .inr h1, .inr h2, .inr h3⟩
    · exact ⟨x, y, z, h, .inl h1, .inl h2, .inr h3⟩
    · exact ⟨x, y, z, h, .inr h1, .inr h2, .inl h3⟩

/-- Two old edges and one new edge, as a common-neighbour condition. -/
theorem mixed_iff (hG : ∀ x y, G x y → G y x) (hF : ∀ x y, F x y → F y x) :
    Mixed S G F ↔ ∃ x y z, (S x ∧ S y ∧ S z) ∧ F x y ∧ G x z ∧ G y z := by
  constructor
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    exact ⟨x, z, y, ⟨hx, hz, hy⟩, hF _ _ h3, h1, hG _ _ h2⟩
  · rintro ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    exact ⟨x, z, y, ⟨hx, hz, hy⟩, h2, hG _ _ h3, hF _ _ h1⟩

/-- **Safety of a matching insertion**, exact: no inserted edge has a surviving common neighbour. -/
theorem matching_safe_iff (hG : ∀ x y, G x y → G y x) (hF : ∀ x y, F x y → F y x)
    (hG0 : ∀ x, ¬ G x x) (hF0 : ∀ x, ¬ F x x) (hM : Matching S F) (hT : ¬ Tri S G) :
    ¬ Tri S (join G F) ↔ ∀ x y, S x → S y → F x y → ∀ z, G x z → G y z → ¬ S z := by
  have h1 : ¬ Tri S F := by
    rintro ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    exact hF0 z (hM y x z hy hx hz (hF _ _ h1) h2 ▸ h3)
  have h2 : ¬ Mixed S F G := by
    rintro ⟨x, y, z, ⟨hx, hy, hz⟩, h1, h2, h3⟩
    exact hG0 z (hM y x z hy hx hz (hF _ _ h1) h2 ▸ h3)
  rw [tri_join_iff, mixed_iff hG hF]
  constructor
  · exact fun h x y hx hy hxy z h3 h4 hz =>
      h (.inr (.inr (.inl ⟨x, y, z, ⟨hx, hy, hz⟩, hxy, h3, h4⟩)))
  · rintro h (h' | h' | ⟨x, y, z, ⟨hx, hy, hz⟩, h3, h4, h5⟩ | h')
    · exact hT h'
    · exact h1 h'
    · exact h x y hx hy h3 z h4 h5 hz
    · exact h2 h'

/-- **Individually safe edges need not be jointly safe**: three edges on three points. -/
theorem jointly_unsafe : ∃ (F : Fin 3 → Fin 3 → Prop), (∀ x y, F x y → F y x) ∧ (∀ x, ¬ F x x) ∧
    (∀ x y, F x y → ¬ Tri (fun _ => True) fun u v => (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    Tri (fun _ => True) F := by
  refine ⟨fun x y => x ≠ y, fun _ _ h => h.symm, fun _ h => h rfl, ?_, ?_⟩ <;>
    · unfold Tri
      decide

/-- Empty insertion: `Hit` says that `Sᶜ` meets every old independent `t`-set. -/
theorem hit_empty_iff {t : ℕ} : Hit S G (fun _ _ => False) t ↔
    ∀ A : Finset V, Ind G A → A.card = t → ∃ x ∈ A, ¬ S x := by
  constructor
  · intro h A hA hc
    by_contra hno
    push Not at hno
    obtain ⟨_, _, _, _, h⟩ := h A hno hA hc
    exact h
  · intro h A hS hA hc
    obtain ⟨x, hx, h⟩ := h A hA hc
    exact absurd (hS x hx) h

end Erdos544.Completion
