import Erdos544.RamseyTargetFrontier

/-!
# `R(3,k) = o(k²)` and the density-one form of part ii

The proof of `R(3,k) = o(k²)` is the averaging argument over all independent sets of a triangle-free
graph (Ajtai-Komlós-Szemerédi 1980 for the theorem; Shearer and Alon-Spencer for this proof), done
by finite counting with no external theorem. Telescoping gives `R(3,k+1) - R(3,k) ≤ ε k` for all `k`
outside a set of natural density zero. This does **not** prove `ErdosPartII`, which asks for all
large `k`.
-/

namespace Erdos544.Density

open Finset SimpleGraph Erdos544.Ext Erdos544.Cover Erdos544.Frontier
open Filter (atTop eventually_ge_atTop eventually_atTop)

theorem two_mul_sum_card_powerset {α : Type*} [DecidableEq α] (L : Finset α) :
    2 * ∑ Y ∈ L.powerset, Y.card = L.card * 2 ^ L.card := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert a L ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha]
    have : ∑ Y ∈ L.powerset, (insert a Y).card = ∑ Y ∈ L.powerset, (Y.card + 1) :=
      sum_congr rfl fun Y hY => card_insert_of_notMem fun h => ha (mem_powerset.1 hY h)
    rw [this, sum_add_distrib, sum_const, card_powerset, smul_eq_mul, mul_one, mul_add, mul_add, ih,
      pow_succ]
    ring

/-- The one-fibre inequality. -/
theorem fibre_ineq {M D x s : ℕ} (hD : M * (4 ^ M + 1) ≤ D) (hs : 2 * s = x * 2 ^ x) :
    M * (2 ^ x + 1) ≤ D + s := by
  rcases le_total x (2 * M) with h | h
  · have h1 : 2 ^ x ≤ 4 ^ M := by
      calc 2 ^ x ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) h
        _ = 4 ^ M := by rw [pow_mul]; norm_num
    have := Nat.mul_le_mul_left M (Nat.add_le_add_right h1 1)
    omega
  · have h1 := Nat.mul_le_mul_right (2 ^ x) h
    have h2 : M ≤ D := le_trans (Nat.le_mul_of_pos_right M (by positivity)) hD
    rw [mul_add, mul_one]
    have h3 : 2 * M * 2 ^ x = 2 * (M * 2 ^ x) := by ring
    omega

section counting
open Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Neighbourhood. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

theorem mem_nb {v x : V} : x ∈ nb G v ↔ G.Adj v x := by simp [nb]

/-- All independent sets. -/
noncomputable def inds (G : SimpleGraph V) : Finset (Finset V) := univ.filter (Indep G)

theorem mem_inds {W : Finset V} : W ∈ inds G ↔ Indep G W := by simp [inds]

/-- Weight of `W` at `v`. -/
noncomputable def wt (G : SimpleGraph V) (D : ℕ) (v : V) (W : Finset V) : ℕ :=
  (if v ∈ W then D else 0) + (W ∩ nb G v).card

/-- Neighbours of `v` with no neighbour in `S`. -/
noncomputable def av (G : SimpleGraph V) (v : V) (S : Finset V) : Finset V :=
  (nb G v).filter fun u => ∀ s ∈ S, ¬ G.Adj u s

/-- The independent sets with a given part outside `N[v]`. -/
theorem fibre_eq (hG : TF G) {v : V} {S : Finset V} (hS : Indep G S)
    (hd : ∀ s ∈ S, s ≠ v ∧ ¬ G.Adj v s) :
    (inds G).filter (fun W => W \ insert v (nb G v) = S) =
      insert (insert v S) ((av G v S).powerset.image fun Y => S ∪ Y) := by
  ext W
  simp only [mem_filter, mem_inds, mem_insert, mem_image, mem_powerset]
  constructor
  · rintro ⟨hW, rfl⟩
    by_cases hv : v ∈ W
    · left
      ext x
      simp only [mem_insert, mem_sdiff, mem_nb, not_or]
      constructor
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · exact Or.inr ⟨hx, hxv, hW v hv x hx⟩
      · rintro (rfl | h)
        · exact hv
        · exact h.1
    · right
      refine ⟨W ∩ nb G v, fun x hx => ?_, ?_⟩
      · rw [mem_inter] at hx
        exact mem_filter.2 ⟨hx.2, fun s hs => hW x hx.1 s (mem_sdiff.1 hs).1⟩
      · ext x
        simp only [mem_union, mem_sdiff, mem_insert, mem_inter, not_or]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hx
          by_cases h : x ∈ nb G v
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl ⟨hx, fun h' => hv (h' ▸ hx), h⟩
  · rintro (rfl | ⟨Y, hY, rfl⟩)
    · constructor
      · intro x hx y hy hxy
        rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
        · exact hxy.ne (hx.trans hy.symm)
        · exact (hd y hy).2 (hx ▸ hxy)
        · exact (hd x hx).2 (hy ▸ hxy.symm)
        · exact hS x hx y hy hxy
      · ext x
        have := hd x
        simp only [mem_sdiff, mem_insert, mem_nb]
        tauto
    · have hYn : ∀ y ∈ Y, G.Adj v y ∧ ∀ s ∈ S, ¬ G.Adj y s := fun y hy =>
        ⟨mem_nb.1 (mem_filter.1 (hY hy)).1, (mem_filter.1 (hY hy)).2⟩
      constructor
      · intro x hx y hy hxy
        rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
        · exact hS x hx y hy hxy
        · exact (hYn y hy).2 x hx hxy.symm
        · exact (hYn x hx).2 y hy hxy
        · exact hG v x y (hYn x hx).1 hxy (hYn y hy).1
      · ext x
        have h1 := hd x
        have h2 := hYn x
        simp only [mem_sdiff, mem_insert, mem_nb, mem_union]
        tauto

/-- **Local occupancy.** On average over all independent sets the weight at `v` is at least `M`. -/
theorem local_occupancy (hG : TF G) {M D : ℕ} (hD : M * (4 ^ M + 1) ≤ D) (v : V) :
    M * (inds G).card ≤ ∑ W ∈ inds G, wt G D v W := by
  let r : Finset V → Finset V := fun W => W \ insert v (nb G v)
  have hmap : ∀ W ∈ inds G, r W ∈ (inds G).image r := fun W hW => mem_image_of_mem r hW
  rw [card_eq_sum_card_fiberwise hmap, ← sum_fiberwise_of_maps_to hmap, mul_sum]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨W₀, hW₀, rfl⟩ := mem_image.1 hS
  have hSi : Indep G (r W₀) := indep_subset (mem_inds.1 hW₀) sdiff_subset
  have hSd : ∀ s ∈ r W₀, s ≠ v ∧ ¬ G.Adj v s := by
    intro s hs
    simpa [r, mem_nb] using (mem_sdiff.1 hs).2
  have hfib := fibre_eq hG hSi hSd
  change M * ((inds G).filter fun W => W \ insert v (nb G v) = r W₀).card ≤
    ∑ W ∈ (inds G).filter (fun W => W \ insert v (nb G v) = r W₀), wt G D v W
  rw [hfib]
  set S := r W₀ with hSdef
  have hL : ∀ x ∈ av G v S, G.Adj v x := fun x hx => mem_nb.1 (mem_filter.1 hx).1
  have hinj : Set.InjOn (fun Y => S ∪ Y) ((av G v S).powerset : Set (Finset V)) := by
    intro Y hY Z hZ h
    have key : ∀ Y ∈ (av G v S).powerset, (S ∪ Y) ∩ nb G v = Y := by
      intro Y hY
      ext x
      have h1 := hSd x
      have h2 : x ∈ Y → G.Adj v x := fun h => hL x (mem_powerset.1 hY h)
      simp only [mem_inter, mem_union, mem_nb]
      tauto
    have h' : S ∪ Y = S ∪ Z := h
    rw [← key Y (mem_coe.1 hY), h', key Z (mem_coe.1 hZ)]
  have hnot : insert v S ∉ (av G v S).powerset.image fun Y => S ∪ Y := by
    intro h
    obtain ⟨Y, hY, h⟩ := mem_image.1 h
    have : v ∈ S ∪ Y := h ▸ mem_insert_self v S
    rcases mem_union.1 this with h' | h'
    · exact (hSd v h').1 rfl
    · exact (hL v (mem_powerset.1 hY h')).ne rfl
  rw [card_insert_of_notMem hnot, card_image_of_injOn hinj, card_powerset, sum_insert hnot,
    sum_image hinj]
  have h1 : D ≤ wt G D v (insert v S) := by simp [wt]
  have h2 : ∑ Y ∈ (av G v S).powerset, Y.card ≤ ∑ Y ∈ (av G v S).powerset, wt G D v (S ∪ Y) := by
    refine sum_le_sum fun Y hY => ?_
    refine (card_le_card fun x hx => ?_).trans (Nat.le_add_left _ _)
    exact mem_inter.2 ⟨mem_union_right _ hx, mem_nb.2 (hL x (mem_powerset.1 hY hx))⟩
  have h3 := fibre_ineq hD (two_mul_sum_card_powerset (av G v S))
  omega

/-- **Triangle-free graphs with independence number `a` have `o(a²)` vertices**, explicitly. -/
theorem card_mul_le (hG : TF G) {a M : ℕ} (hC : Cap G a) (ha : M * (4 ^ M + 1) ≤ a) :
    Fintype.card V * M ≤ 2 * a ^ 2 := by
  have h1 : ∑ v : V, M * (inds G).card ≤ ∑ v : V, ∑ W ∈ inds G, wt G a v W :=
    sum_le_sum fun v _ => local_occupancy hG ha v
  rw [sum_comm, sum_const, card_univ, smul_eq_mul] at h1
  have hdeg : ∀ v, (nb G v).card ≤ a := fun v => hC _ fun x hx y hy h =>
    hG v x y (mem_nb.1 hx) h (mem_nb.1 hy)
  have h2 : ∀ W ∈ inds G, ∑ v : V, wt G a v W ≤ 2 * a ^ 2 := by
    intro W hW
    have hWa := hC W (mem_inds.1 hW)
    have e1 : ∑ v : V, (if v ∈ W then a else 0) = W.card * a := by simp
    have e2 : ∑ v : V, (W ∩ nb G v).card = ∑ w ∈ W, (nb G w).card := by
      have : ∀ v : V, (W ∩ nb G v).card = ∑ w ∈ W, if G.Adj v w then 1 else 0 := by
        intro v
        rw [← filter_mem_eq_inter, card_filter]
        simp only [mem_nb]
      simp only [this]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [nb, card_filter]
      simp only [G.adj_comm]
    have e3 : ∑ w ∈ W, (nb G w).card ≤ W.card * a := by
      simpa using sum_le_card_nsmul W _ a fun w _ => hdeg w
    simp only [wt, sum_add_distrib, e1, e2]
    have := Nat.mul_le_mul_right a hWa
    nlinarith
  have h3 := h1.trans (sum_le_card_nsmul _ _ _ h2)
  rw [smul_eq_mul] at h3
  have hpos : 0 < (inds G).card := card_pos.2 ⟨∅, mem_inds.2 (by simp [Indep])⟩
  have h4 : (inds G).card * (Fintype.card V * M) ≤ (inds G).card * (2 * a ^ 2) := by
    calc _ = Fintype.card V * (M * (inds G).card) := by ring
      _ ≤ _ := h3
  exact Nat.le_of_mul_le_mul_left h4 hpos

end counting

/-! ## Ramsey numbers -/

/-- Explicit form: `M (R(3,a+1) - 1) ≤ 2a²` once `a ≥ M(4^M + 1)`. -/
theorem ramsey_mul_le {a M : ℕ} (ha : M * (4 ^ M + 1) ≤ a) :
    classicalRamsey 3 (a + 1) * M ≤ 2 * a ^ 2 + M := by
  obtain ⟨n, G, h1, h2, h3⟩ := exists_critical a
  have := card_mul_le h1 h2 ha
  rw [Fintype.card_fin] at this
  rw [← h3, add_mul, one_mul]
  omega

/-- `R(3,k) = o(k²)`. -/
theorem ramsey_subquadratic {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, (classicalRamsey 3 (a + 1) : ℝ) ≤ ε * (a : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  filter_upwards [eventually_ge_atTop (M * (4 ^ M + 1)), eventually_ge_atTop (K + 1)] with a h1 h2
  have h3 : (classicalRamsey 3 (a + 1) : ℝ) * M ≤ 2 * (a : ℝ) ^ 2 + M := by
    exact_mod_cast ramsey_mul_le h1
  have h4 : 4 < ε * M := by rwa [div_lt_iff₀ hε, mul_comm] at hM
  have h5 : 2 < ε * K := by rwa [div_lt_iff₀ hε, mul_comm] at hK
  have h6 : (K : ℝ) + 1 ≤ a := by exact_mod_cast h2
  have h7 : 2 ≤ ε * (a : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [mul_le_mul_of_nonneg_left h6 hε.le, mul_nonneg hε.le (sq_nonneg ((a : ℝ) - 1))]
  by_contra hlt
  rw [not_le] at hlt
  have h8 := mul_lt_mul_of_pos_right hlt hM0
  nlinarith [mul_le_mul_of_nonneg_right h7 hM0.le, sq_nonneg (a : ℝ)]

/-- The gap `R(3,k+1) - R(3,k)`. -/
noncomputable def gap (k : ℕ) : ℝ :=
  (classicalRamsey 3 (k + 1) : ℝ) - (classicalRamsey 3 k : ℝ)

theorem gap_nonneg (a : ℕ) : 0 ≤ gap (a + 1) := by
  have : (classicalRamsey 3 (a + 1) : ℝ) ≤ classicalRamsey 3 (a + 1 + 1) := by
    exact_mod_cast ramsey_mono a
  unfold gap; linarith

theorem sum_gap (K : ℕ) : ∑ a ∈ range K, gap (a + 1) =
    (classicalRamsey 3 (K + 1) : ℝ) - classicalRamsey 3 1 :=
  sum_range_sub (fun a => (classicalRamsey 3 (a + 1) : ℝ)) K

open Classical in
/-- **Part ii holds on a set of density one.** For all `ε, η > 0` and all large `K`, at most `η K`
of the `k < K` satisfy `R(3,k+1) - R(3,k) > ε k`. Unconditional. -/
theorem partII_density_one {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∀ᶠ K : ℕ in atTop,
    (((range K).filter fun k : ℕ => ε * k < gap k).card : ℝ) ≤ η * K := by
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / η)
  filter_upwards [ramsey_subquadratic (show 0 < ε * η ^ 2 / 16 by positivity),
    eventually_ge_atTop (L + 1)] with K h1 h2
  by_contra hlt
  rw [not_le] at hlt
  have hLK : (L : ℝ) + 1 ≤ K := by exact_mod_cast h2
  have hηK : 4 < η * K := by
    rw [div_lt_iff₀ hη, mul_comm] at hL
    nlinarith
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, η * K / 2 ≤ m ∧ (m : ℝ) < η * K / 2 + 1 :=
    ⟨⌈η * K / 2⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  set Q := (range K).filter fun k : ℕ => ε * k < gap k with hQ
  have hc : (Q.card : ℝ) - m ≤ (Q \ range m).card := by
    have := le_card_sdiff (range m) Q
    rw [card_range] at this
    have h : Q.card ≤ (Q \ range m).card + m := by omega
    have : (Q.card : ℝ) ≤ (Q \ range m).card + m := by exact_mod_cast h
    linarith
  have hm0 : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hm1
    push_cast at hm1
    linarith
  have hsub : (Q \ range m).image (fun k => k - 1) ⊆ range K := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    have := mem_range.1 (mem_filter.1 (mem_sdiff.1 hk).1).1
    exact mem_range.2 (by omega)
  have hge : ∀ k ∈ Q \ range m, m ≤ k := fun k hk => by
    simpa using (mem_sdiff.1 hk).2
  have hinj : Set.InjOn (fun k : ℕ => k - 1) (Q \ range m : Finset ℕ) := by
    intro x hx y hy hxy
    have h1 := hge x (mem_coe.1 hx)
    have h2 := hge y (mem_coe.1 hy)
    have : x - 1 = y - 1 := hxy
    omega
  have hsum : ∑ k ∈ Q \ range m, gap k ≤ (classicalRamsey 3 (K + 1) : ℝ) := by
    have e1 : ∑ k ∈ Q \ range m, gap k = ∑ a ∈ (Q \ range m).image (fun k => k - 1), gap (a + 1) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun k hk => ?_
      have := hge k hk
      rw [Nat.sub_add_cancel (by omega)]
    rw [e1]
    have e2 := sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => gap_nonneg a
    rw [sum_gap] at e2
    have : (0 : ℝ) ≤ classicalRamsey 3 1 := Nat.cast_nonneg _
    linarith
  have hlow : ((Q \ range m).card : ℝ) * (ε * m) ≤ ∑ k ∈ Q \ range m, gap k := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun k hk => ?_
    have h3 : ε * k < gap k := (mem_filter.1 (mem_sdiff.1 hk).1).2
    have h4 : (m : ℝ) ≤ k := by exact_mod_cast hge k hk
    nlinarith
  have h5 : η * K / 4 ≤ (Q \ range m).card := by linarith
  have h6 : η * K / 4 * (ε * (η * K / 2)) ≤ (Q \ range m).card * (ε * m) :=
    mul_le_mul h5 (mul_le_mul_of_nonneg_left hm1 hε.le) (by positivity) (by positivity)
  have h7 : η * K / 4 * (ε * (η * K / 2)) = 2 * (ε * η ^ 2 / 16 * (K : ℝ) ^ 2) := by ring
  have h8 : 0 < ε * η ^ 2 / 16 * (K : ℝ) ^ 2 := by
    have : (0 : ℝ) < K := by linarith [Nat.cast_nonneg (α := ℝ) L]
    positivity
  linarith

/-- In particular the gap is at most `ε k` for infinitely many `k`: `liminf gap/k = 0`. -/
theorem frequently_small_gap {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k : ℕ in atTop, gap k ≤ ε * k := by
  classical
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨K, h1, h2⟩ := ((partII_density_one hε (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (eventually_ge_atTop (2 * N + 1))).exists
  have h3 : range K \ range N ⊆ (range K).filter fun k : ℕ => ε * k < gap k := fun k hk =>
    mem_filter.2 ⟨(mem_sdiff.1 hk).1, not_le.1 (hN k (by simpa using (mem_sdiff.1 hk).2))⟩
  have h4 := card_le_card h3
  have h5 := le_card_sdiff (range N) (range K)
  rw [card_range, card_range] at h5
  have h6 : (K : ℝ) ≤ ((range K).filter fun k : ℕ => ε * k < gap k).card + N := by
    exact_mod_cast (show K ≤ _ + N by omega)
  have h7 : (2 : ℝ) * N + 1 ≤ K := by exact_mod_cast h2
  linarith

/-- No linear lower bound on the gap holds eventually. -/
theorem no_eventual_linear_gap : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ε * k ≤ gap k := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨k, h1, h2, h3⟩ := ((frequently_small_gap (half_pos hε)).and_eventually
    (h.and (eventually_ge_atTop 1))).exists
  have : (1 : ℝ) ≤ k := by exact_mod_cast h3
  nlinarith

end Erdos544.Density
