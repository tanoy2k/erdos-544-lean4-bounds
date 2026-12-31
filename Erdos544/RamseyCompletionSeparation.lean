import Erdos544.RamseyMixedCompletion

/-!
# A completion that beats every ordinary blocker

Numeric data only; the checkers and their soundness are in `Erdos544.RamseyMixedCompletion`.
Searches run in the Lean kernel (`decide +kernel`), not by `native_decide`.
-/

namespace Erdos544.Mixed

open Finset SimpleGraph Erdos544.Ext Erdos544.Cover Erdos544.Exchange Erdos544.Completion

/-! ## Separation on a triangle-free graph with 22 vertices and independence number 6 -/

/-- Neighbour masks of a graph from McKay's list of `(3,7;22)` graphs (index 52). -/
def hostMask : List ℕ :=
  [245792, 2113952, 1081952, 136272, 75912, 786439, 2621580, 1310802, 761858, 479236,
  1394696, 2786320, 3703304, 3424528, 534019, 268549, 2098961, 1051401, 42656, 22880,
  144516, 79938]

/-- Forty-one independent 6-sets. -/
def hostSets : List ℕ :=
  [2883605, 144516, 533637, 2097549, 630794, 397334, 173216, 208962, 10920, 3932169,
  1573387, 5397, 761984, 14343, 80032, 5488, 346124, 2277536, 689170, 2098961, 3146505,
  3162416, 136304, 598156, 79968, 1378314, 1329416, 1081938, 2146472, 3703312, 1619,
  2131504, 217184, 18856, 1163360, 1049456, 1394752, 268609, 697346, 2753668, 284932]

/-- Neighbour mask of a vertex. -/
def hm (v : ℕ) : ℕ := hostMask.getD v 0

def host : SimpleGraph (Fin 22) := ofMasks 22 hm (by decide +kernel) (by decide +kernel)
instance : DecidableRel host.Adj := fun x y =>
  inferInstanceAs (Decidable ((hm x).testBit y = true))

/-- The single inserted edge. -/
def ins : SimpleGraph (Fin 22) := ofEdges [(16, 19)]
instance : DecidableRel ins.Adj := inferInstanceAs (DecidableRel (ofEdges _).Adj)

/-- The deleted set. -/
def del : Finset (Fin 22) := {0, 8, 11, 15, 17}

theorem host_tf : TF host := ofMasks_tf (by decide +kernel)

/-- The host has independence number at most 6. -/
theorem host_cap : Cap host 6 := by
  have h : noInd hm (List.range 22) 0 7 = true := by decide +kernel
  intro A hA
  by_contra hlt
  obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (show 7 ≤ A.card by omega)
  exact noInd_sound (G := host) (fun x y h => h) _ _ _ h B (fun x _ => List.mem_range.2 x.2)
    (fun x _ => Nat.zero_testBit _) (indep_subset hA hB) hc

theorem hostSets_spec : ∀ s ∈ hostSets,
    (univ.filter fun x : Fin 22 => s.testBit x = true).card = 6 ∧
      ∀ x y : Fin 22, s.testBit x = true → s.testBit y = true → ¬ host.Adj x y := by
  decide +kernel

/-- **Every ordinary blocker of the host has at least 6 vertices.** -/
theorem host_blocker (T : Finset (Fin 22)) (hT : MixedCert host ⊥ T 6) : 6 ≤ T.card := by
  have h : allMiss 22 hostSets 5 0 0 = true := by decide +kernel
  by_contra hlt
  obtain ⟨s, hs, -, h2⟩ := allMiss_sound 5 0 0 h T (by omega) (fun x _ => Nat.zero_testBit _)
  obtain ⟨h3, h4⟩ := hostSets_spec s hs
  refine (empty_cert_iff host_tf).1 hT _ (fun x hx y hy => ?_) h3 (Finset.disjoint_left.2 ?_)
  · exact h4 x y (mem_filter.1 hx).2 (mem_filter.1 hy).2
  · intro x hx hxT
    exact Bool.false_ne_true ((h2 x hxT).symm.trans (mem_filter.1 hx).2)

/-- **Five deletions and one insertion suffice.** -/
theorem host_completion : MixedCert host ins del 6 := by
  have hsafe : ∀ x y, x ∉ del → y ∉ del → ins.Adj x y → ∀ z, host.Adj x z → host.Adj y z → z ∈ del := by
    decide +kernel
  have hmat : ∀ x y z, ins.Adj x y → ins.Adj x z → y = z := by decide +kernel
  refine (matching_cert_iff host_tf fun x y z _ _ _ => hmat x y z).2 ⟨hsafe, ?_⟩
  have h : noInd (fun v => hm v ||| (if v = 16 then 2 ^ 19 else 0)) (List.range 22)
      (2 ^ 0 + 2 ^ 8 + 2 ^ 11 + 2 ^ 15 + 2 ^ 17) 6 = true := by decide +kernel
  have hnb : ∀ x y : Fin 22, (hm x ||| (if x.val = 16 then 2 ^ 19 else 0)).testBit y
      = true → (host ⊔ ins).Adj x y := by
    have : ∀ x y : Fin 22, (hm x ||| (if x.val = 16 then 2 ^ 19 else 0)).testBit y
      = true → host.Adj x y ∨ ins.Adj x y := by decide +kernel
    exact this
  have hforb : ∀ x : Fin 22, x ∉ del →
      (2 ^ 0 + 2 ^ 8 + 2 ^ 11 + 2 ^ 15 + 2 ^ 17).testBit x.val = false := by decide +kernel
  rw [hit_iff]
  rintro ⟨A, hS, hA, hc⟩
  exact noInd_sound (G := host ⊔ ins) hnb _ _ _ h A (fun x _ => List.mem_range.2 x.2)
    (fun x hx => hforb x (hS x hx)) hA hc

/-- **Strict separation of minimum deletion cost** on one triangle-free graph with 22 vertices and
independence number at most 6: a completion with 5 deletions exists, no ordinary blocker has fewer
than 6 vertices. The gap `R(3,7) - R(3,6) = 5` is not improved by this. -/
theorem strict_separation : TF host ∧ Cap host 6 ∧ (MixedCert host ins del 6 ∧ del.card = 5) ∧
    ∀ T, MixedCert host ⊥ T 6 → 6 ≤ T.card :=
  ⟨host_tf, host_cap, ⟨host_completion, by decide⟩, host_blocker⟩

end Erdos544.Mixed
