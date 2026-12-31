import Erdos544.RamseyExtensionProfile

/-!
# Erdős 544: superlinear growth by a finite fibre, and the fractional barrier

`Cap G a` : independence number at most `a`. A graph is extremal for `a = k - 1` when it is
triangle-free, `Cap G a`, and has `R(3,a+1) - 1` vertices.
-/

namespace Erdos544.Frac

open Finset SimpleGraph Erdos544.Ext

variable {V : Type*}

/-! ## A 4-vertex fibre: `(n, α) ↦ (4n, ≤ 3α)` -/

/-- Edges inside a fibre: only `0 - 1`. -/
def fib (i j : Fin 4) : Bool := (i, j) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 0)]

/-- Edges between fibres over adjacent vertices. -/
def crs (i j : Fin 4) : Bool :=
  (i, j) ∈ [((0 : Fin 4), (0 : Fin 4)), (0, 3), (3, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3),
    (3, 2), (3, 3)]

/-- Three families of fibre traces; each is pairwise joined by `crs`. -/
def fam (s : Fin 3) (A : Finset (Fin 4)) : Bool :=
  match s with
  | 0 => decide (2 ∈ A ∨ 3 ∈ A)
  | 1 => decide (1 ∈ A ∨ (2 ∈ A ∧ (0 ∈ A ∨ 3 ∈ A)))
  | 2 => decide (A ∈ [({0} : Finset (Fin 4)), {0, 3}, {0, 2, 3}, {1, 2, 3}])

theorem fib_symm : ∀ i j, fib i j = true → fib j i = true := by decide
theorem fib_irrefl : ∀ i, fib i i = false := by decide
theorem crs_symm : ∀ i j, crs i j = true → crs j i = true := by decide
theorem fib_tf : ∀ i j l, fib i j = true → fib j l = true → fib i l = true → False := by decide
theorem fib_crs : ∀ i j l, fib i j = true → crs i l = true → crs j l = true → False := by decide

theorem fam_hit : ∀ s A B, fam s A = true → fam s B = true →
    ∃ i ∈ A, ∃ j ∈ B, crs i j = true := by decide +kernel

theorem fam_count : ∀ A : Finset (Fin 4), (∀ i ∈ A, ∀ j ∈ A, fib i j = false) →
    A.card ≤ (univ.filter (fun s => fam s A = true)).card := by decide +kernel

/-- The lift of `G` along the fibre. -/
def lift (G : SimpleGraph V) : SimpleGraph (V × Fin 4) where
  Adj x y := (G.Adj x.1 y.1 ∧ crs x.2 y.2 = true) ∨ (x.1 = y.1 ∧ fib x.2 y.2 = true)
  symm := ⟨by
    rintro x y (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h.symm, crs_symm _ _ h'⟩
    · exact Or.inr ⟨h.symm, fib_symm _ _ h'⟩⟩
  loopless := ⟨by
    rintro x (⟨h, -⟩ | ⟨-, h⟩)
    · exact SimpleGraph.irrefl _ h
    · rw [fib_irrefl] at h; exact Bool.noConfusion h⟩

theorem lift_tf {G : SimpleGraph V} (hG : TF G) : TF (lift G) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ ⟨w, l⟩ (⟨h1, c1⟩ | ⟨h1, c1⟩) (⟨h2, c2⟩ | ⟨h2, c2⟩) (⟨h3, c3⟩ | ⟨h3, c3⟩) <;>
    simp only at h1 h2 h3 c1 c2 c3
  · exact hG _ _ _ h1 h2 h3
  · subst h3; exact fib_crs _ _ _ c3 c1 (crs_symm _ _ c2)
  · subst h2; exact fib_crs _ _ _ c2 (crs_symm _ _ c1) (crs_symm _ _ c3)
  · subst h2; subst h3; exact SimpleGraph.irrefl _ h1
  · subst h1; exact fib_crs _ _ _ c1 c3 c2
  · subst h1; subst h3; exact SimpleGraph.irrefl _ h2
  · subst h1; subst h2; exact SimpleGraph.irrefl _ h3
  · exact fib_tf _ _ _ c1 c2 c3

theorem lift_cap [Fintype V] {G : SimpleGraph V} {a : ℕ} (hC : Cap G a) : Cap (lift G) (3 * a) := by
  classical
  intro S hS
  let tr : V → Finset (Fin 4) := fun v => univ.filter (fun i => (v, i) ∈ S)
  have htr : ∀ v i, i ∈ tr v ↔ (v, i) ∈ S := fun v i => by simp [tr]
  have h1 : S.card = ∑ v, (tr v).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => by simp)]
    refine sum_congr rfl (fun v _ => ?_)
    refine card_bij' (fun x _ => x.2) (fun i _ => (v, i)) ?_ ?_ ?_ ?_
    · rintro ⟨u, i⟩ h
      obtain ⟨h', rfl⟩ := mem_filter.1 h
      exact (htr _ _).2 h'
    · intro i hi
      exact mem_filter.2 ⟨(htr _ _).1 hi, rfl⟩
    · rintro ⟨u, i⟩ h
      obtain ⟨h', rfl⟩ := mem_filter.1 h
      rfl
    · intro i _; rfl
  have h2 : ∀ v, (tr v).card ≤ ∑ s : Fin 3, if fam s (tr v) = true then 1 else 0 := fun v => by
    have := fam_count (tr v) (fun i hi j hj => by
      by_contra h
      exact hS _ ((htr v i).1 hi) _ ((htr v j).1 hj) (Or.inr ⟨rfl, by simpa using h⟩))
    exact this.trans (card_filter _ _).le
  have h3 : ∀ s : Fin 3, ∑ v, (if fam s (tr v) = true then 1 else 0) ≤ a := fun s => by
    rw [← card_filter]
    refine hC _ (fun u hu v hv huv => ?_)
    obtain ⟨i, hi, j, hj, hij⟩ := fam_hit s _ _ (mem_filter.1 hu).2 (mem_filter.1 hv).2
    exact hS _ ((htr u i).1 hi) _ ((htr v j).1 hj) (Or.inl ⟨huv, hij⟩)
  calc S.card = ∑ v, (tr v).card := h1
    _ ≤ ∑ v, ∑ s : Fin 3, (if fam s (tr v) = true then 1 else 0) := sum_le_sum (fun v _ => h2 v)
    _ = ∑ s : Fin 3, ∑ v, (if fam s (tr v) = true then 1 else 0) := sum_comm
    _ ≤ ∑ _s : Fin 3, a := sum_le_sum (fun s _ => h3 s)
    _ = 3 * a := by simp

theorem tower (j : ℕ) : ∃ G : SimpleGraph (Fin (4 ^ j)), TF G ∧ Cap G (3 ^ j) := by
  induction j with
  | zero =>
    exact ⟨⊥, fun u v w h => h.elim, fun A _ => (card_le_univ A).trans (by simp)⟩
  | succ j ih =>
    obtain ⟨G, h1, h2⟩ := ih
    let e : Fin (4 ^ (j + 1)) ≃ Fin (4 ^ j) × Fin 4 :=
      (finCongr (pow_succ 4 j)).trans finProdFinEquiv.symm
    refine ⟨(lift G).comap e.toEmbedding, (lift_tf h1).comap _, ?_⟩
    have := (lift_cap h2).comap e.toEmbedding
    rwa [show 3 ^ (j + 1) = 3 * 3 ^ j by ring]

/-- `R(3, 3^j + 1) > 4^j`, elementary. -/
theorem ramsey_pow (j : ℕ) : 4 ^ j < classicalRamsey 3 (3 ^ j + 1) := by
  obtain ⟨G, h1, h2⟩ := tower j
  simpa using card_lt_ramsey h1 h2

/-- **Superlinear growth**, no external theorem: `R(3,a+1) > c (a + c)` for large `a`. -/
theorem ramsey_superlinear (c : ℕ) : ∃ K, ∀ a, K ≤ a → c * (a + c) < classicalRamsey 3 (a + 1) := by
  have hb : ∀ j : ℕ, (3 + j) * 3 ^ j ≤ 3 * 4 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e3 : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
      have e4 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
      rw [e3, e4]
      nlinarith [Nat.zero_le (j * 3 ^ j)]
  refine ⟨3 ^ (3 * (3 * c + c * c)), fun a ha => ?_⟩
  have ha0 : a ≠ 0 := by
    have : 0 < 3 ^ (3 * (3 * c + c * c)) := by positivity
    omega
  set j := Nat.log 3 a with hj
  have h1 : 3 ^ j ≤ a := Nat.pow_log_le_self 3 ha0
  have h2 : a < 3 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h3 : 3 * (3 * c + c * c) ≤ j := Nat.le_log_of_pow_le (by norm_num) ha
  obtain ⟨G, g1, g2⟩ := tower j
  have h4 : 4 ^ j < classicalRamsey 3 (a + 1) := by
    simpa using card_lt_ramsey g1 (fun A hA => (g2 A hA).trans h1)
  refine lt_of_le_of_lt ?_ h4
  have h5 := hb j
  have h6 : 3 * (3 * c + c * c) * 3 ^ j ≤ (3 + j) * 3 ^ j := Nat.mul_le_mul_right _ (by omega)
  have h7 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have h8 : c * (a + c) ≤ (3 * c + c * c) * 3 ^ j := by
    have : a ≤ 3 * 3 ^ j := by rw [pow_succ] at h2; omega
    nlinarith [Nat.mul_le_mul_left c this, Nat.mul_le_mul_left (c * c) h7]
  nlinarith

/-! ## Common non-neighbourhoods of near-maximum sets -/

open Classical in
/-- Vertices whose neighbourhood misses `I`. -/
noncomputable def miss [Fintype V] (G : SimpleGraph V) (I : Finset V) : Finset V :=
  univ.filter (fun v => ∀ x ∈ I, ¬ G.Adj v x)

theorem miss_card [Fintype V] {G : SimpleGraph V} {a : ℕ} (hT : TF G) (hC : Cap G a)
    {I : Finset V} (hI : Indep G I) : (miss G I).card ≤ I.card + (a - I.card + 1) ^ 2 := by
  classical
  have h1 : (miss G I \ I).card ≤ (a - I.card + 1) ^ 2 := by
    refine card_le_sq hT _ _ (fun A hA hi => ?_)
    have hd : Disjoint I A := by
      rw [Finset.disjoint_left]
      exact fun x hx hx' => (mem_sdiff.1 (hA hx')).2 hx
    have hm : ∀ x ∈ A, ∀ y ∈ I, ¬ G.Adj x y := fun x hx =>
      (mem_filter.1 (mem_sdiff.1 (hA hx)).1).2
    have := hC (I ∪ A) (by
      intro x hx y hy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact hI x hx y hy
      · exact fun h => hm y hy x hx h.symm
      · exact hm x hx y hy
      · exact hi x hx y hy)
    rw [card_union_of_disjoint hd] at this
    omega
  have h2 : (miss G I).card ≤ I.card + (miss G I \ I).card := by
    rw [← card_sdiff_add_card_inter (miss G I) I, add_comm]
    exact Nat.add_le_add_right (card_le_card inter_subset_right) _
  omega

/-! ## The fractional barrier -/

open Classical in
/-- **Fractional barrier.** If `n ≥ m (a + m)`, the exact edgeless port LP for gain `m` is feasible:
total weight `m` on independent ports, and for every independent `I` the ports missing `I`
have weight at most `1 + a - |I|`. The weights are uniform on neighbourhoods. -/
theorem fractional_feasible [Fintype V] [Nonempty V] {G : SimpleGraph V} {a m : ℕ}
    (hT : TF G) (hC : Cap G a) (hn : m * (a + m) ≤ Fintype.card V) :
    ∃ z : Finset V → ℚ, (∀ P, 0 ≤ z P) ∧ (∀ P, z P ≠ 0 → Indep G P) ∧ ∑ P, z P = m ∧
      ∀ I, Indep G I → ∑ P ∈ univ.filter (fun P => Disjoint P I), z P ≤ 1 + a - I.card := by
  let N : V → Finset V := fun v => univ.filter (G.Adj v)
  have hN : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let z : Finset V → ℚ := fun P => (m / Fintype.card V) * (univ.filter (fun v => N v = P)).card
  have hz : ∀ T : Finset (Finset V), ∑ P ∈ T, z P =
      (m / Fintype.card V) * (univ.filter (fun v => N v ∈ T)).card := by
    intro T
    simp only [z]
    rw [← mul_sum, ← Nat.cast_sum]
    congr 2
    have hfib := card_eq_sum_card_fiberwise (f := N) (s := univ.filter (fun v => N v ∈ T)) (t := T)
      (fun v hv => by simpa using hv)
    rw [hfib]
    refine sum_congr rfl (fun P hP => congrArg _ ?_)
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hP, h⟩, fun h => h.2⟩
  refine ⟨z, fun P => by positivity, fun P hP => ?_, ?_, fun I hI => ?_⟩
  · have : (univ.filter (fun v => N v = P)).Nonempty := by
      rw [← card_pos]
      by_contra h
      apply hP
      simp only [z]
      rw [Nat.eq_zero_of_not_pos h]; simp
    obtain ⟨v, hv⟩ := this
    rw [← (mem_filter.1 hv).2]
    intro x hx y hy hxy
    exact hT v x y (mem_filter.1 hx).2 hxy (mem_filter.1 hy).2
  · rw [hz]; simp
  · rw [hz]
    have he : (univ.filter (fun v => N v ∈ univ.filter (fun P => Disjoint P I))) = miss G I := by
      ext v
      simp only [mem_filter, mem_univ, true_and, miss, N, Finset.disjoint_left]
      exact ⟨fun h x hx hv => h hv hx, fun h x hv hx => h x hx hv⟩
    rw [he]
    have hIa := hC I hI
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hIa
    have hda : a - I.card = d := by omega
    have key : m * (miss G I).card ≤ Fintype.card V * (1 + d) := by
      by_cases hdm : m ≤ 1 + d
      · calc m * (miss G I).card ≤ (1 + d) * Fintype.card V :=
              Nat.mul_le_mul hdm (card_le_univ _)
          _ = _ := by ring
      · have h1 := miss_card hT hC hI
        rw [hda] at h1
        have h2 : (miss G I).card ≤ (a + m) * (1 + d) := by
          have : d + 1 ≤ m := by omega
          nlinarith [Nat.mul_le_mul_right (1 + d) this, Nat.zero_le (a * d),
            Nat.zero_le (I.card * d)]
        calc m * (miss G I).card ≤ m * ((a + m) * (1 + d)) := Nat.mul_le_mul_left _ h2
          _ = m * (a + m) * (1 + d) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hn
    have key' : (m : ℚ) * (miss G I).card ≤ Fintype.card V * (1 + d) := by exact_mod_cast key
    have hd' : (a : ℚ) = I.card + d := by exact_mod_cast hd
    rw [hd', div_mul_eq_mul_div, div_le_iff₀ hN]
    linarith

/-! ## Each single row is almost always satisfied by neighbourhood ports -/

open Classical in
/-- Port tuples `N(f 1), …, N(f m)` violating the row of `I`. -/
noncomputable def viol [Fintype V] (G : SimpleGraph V) (a m : ℕ) (I : Finset V) :
    Finset (Fin m → V) :=
  univ.filter (fun f => a + 2 ≤ I.card + (univ.filter (fun i => f i ∈ miss G I)).card)

theorem viol_level [Fintype V] {G : SimpleGraph V} {a m : ℕ} {I : Finset V} {f : Fin m → V}
    (hf : f ∈ viol G a m I) : a + 2 ≤ I.card + m := by
  classical
  have h1 := (mem_filter.1 hf).2
  have h2 := card_le_univ (univ.filter (fun i => f i ∈ miss G I))
  rw [Fintype.card_fin] at h2
  omega

theorem viol_card [Fintype V] {G : SimpleGraph V} {a m : ℕ} (hT : TF G) (hC : Cap G a)
    {I : Finset V} (hI : Indep G I) :
    Fintype.card V ^ 2 * (viol G a m I).card ≤
      (m * (a + m * m)) ^ 2 * Fintype.card V ^ m := by
  classical
  have hIa := hC I hI
  rcases (viol G a m I).eq_empty_or_nonempty with h0 | ⟨g, hg⟩
  · rw [h0]; simp
  have hdm : a - I.card + 2 ≤ m := by
    have := viol_level hg
    omega
  set W := miss G I with hW
  have hw : W.card ≤ a + m * m := by
    have h1 := miss_card hT hC hI
    rw [← hW] at h1
    have h2 : (a - I.card + 1) ^ 2 ≤ m * m := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  let T : Fin m × Fin m → Finset (Fin m → V) := fun p =>
    Fintype.piFinset (fun k => if k = p.1 ∨ k = p.2 then W else univ)
  have hsub : viol G a m I ⊆ (univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).biUnion T := by
    intro f hf
    have h1 := (mem_filter.1 hf).2
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1
      (show 1 < (univ.filter (fun i => f i ∈ miss G I)).card by omega)
    refine mem_biUnion.2 ⟨(i, j), by simpa using hij, Fintype.mem_piFinset.2 (fun k => ?_)⟩
    by_cases hk : k = i ∨ k = j
    · simp only [hk, ite_true]
      rcases hk with rfl | rfl
      · exact (mem_filter.1 hi).2
      · exact (mem_filter.1 hj).2
    · simp [hk]
  have hT2 : ∀ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2),
      (T p).card ≤ W.card ^ 2 * Fintype.card V ^ (m - 2) := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := by simpa using hp
    have hf : univ.filter (fun k => k = i ∨ k = j) = {i, j} := by ext k; simp
    have hc : (univ.filter (fun k => ¬ (k = i ∨ k = j))).card = m - 2 := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun k => k = i ∨ k = j)
      rw [hf, card_pair hij, card_univ, Fintype.card_fin] at this
      omega
    simp only [T, Fintype.card_piFinset]
    have : ∀ k, (if k = i ∨ k = j then W else univ).card =
        if k = i ∨ k = j then W.card else Fintype.card V := fun k => by split_ifs <;> rfl
    simp_rw [this]
    rw [prod_ite, prod_const, prod_const, hf, card_pair hij, hc]
  have hU : (viol G a m I).card ≤ (m * m) * (W.card ^ 2 * Fintype.card V ^ (m - 2)) := by
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hT2).trans
      (Nat.mul_le_mul_right _ ?_))
    calc _ ≤ (univ : Finset (Fin m × Fin m)).card := card_le_univ _
      _ = m * m := by simp
  have hp : Fintype.card V ^ 2 * Fintype.card V ^ (m - 2) = Fintype.card V ^ m := by
    rw [← pow_add]; congr 1; omega
  calc _ ≤ Fintype.card V ^ 2 * ((m * m) * (W.card ^ 2 * Fintype.card V ^ (m - 2))) :=
        Nat.mul_le_mul_left _ hU
    _ = (m * W.card) ^ 2 * (Fintype.card V ^ 2 * Fintype.card V ^ (m - 2)) := by ring
    _ = (m * W.card) ^ 2 * Fintype.card V ^ m := by rw [hp]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) 2)

/-- Under gap `< m` every tuple of neighbourhood ports violates some row. -/
theorem exists_viol [Fintype V] {G : SimpleGraph V} {a m : ℕ} (hT : TF G) (hC : Cap G a)
    (hn : Fintype.card V + 1 = classicalRamsey 3 (a + 1))
    (hgap : classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m) (f : Fin m → V) :
    ∃ I, Indep G I ∧ f ∈ viol G a m I := by
  classical
  obtain ⟨A, X, h1, -, h3, h4, -⟩ := small_gap_obstruction (H := (⊥ : SimpleGraph (Fin m)))
    (B := fun v i => G.Adj (f i) v) hn hC
    (by
      rw [ext_tf_iff]
      exact ⟨hT, fun u v w h => h.elim, fun w u v h h' h'' => hT _ _ _ h h'' h',
        fun v x y _ _ h => h.elim⟩) (by simpa using hgap)
  refine ⟨A, h1, mem_filter.2 ⟨mem_univ _, h4.trans (Nat.add_le_add_left (card_le_card ?_) _)⟩⟩
  intro i hi
  exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, fun x hx => h3 x hx i hi⟩⟩

/-! ## Eventual statements, unconditional -/

/-- For fixed `m`, the edgeless port LP for gain `m` is feasible on every extremal graph with `k`
large. So no fractional (LP-dual) certificate can refute an `m`-vertex edgeless extension. -/
theorem eventually_fractional_feasible (m : ℕ) : ∃ K, ∀ a, K ≤ a → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    TF G → Cap G a → n + 1 = classicalRamsey 3 (a + 1) →
    ∃ z : Finset (Fin n) → ℚ, (∀ P, 0 ≤ z P) ∧ (∀ P, z P ≠ 0 → Indep G P) ∧ ∑ P, z P = m ∧
      ∀ I, Indep G I → ∑ P ∈ univ.filter (fun P => Disjoint P I), z P ≤ 1 + a - I.card := by
  obtain ⟨K, hK⟩ := ramsey_superlinear (m + 1)
  refine ⟨K, fun a ha n G hT hC hn => ?_⟩
  have h := hK a ha
  have h' : m * (a + m) + 1 ≤ (m + 1) * (a + (m + 1)) := by nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨z, h1, h2, h3, h4⟩ :=
    fractional_feasible (m := m) hT hC (by rw [Fintype.card_fin]; omega)
  refine ⟨z, h1, h2, h3, fun I hI => ?_⟩
  have := h4 I hI
  convert this

/-- For fixed `m, L` and `k` large, each row is violated by at most a `1/L²` fraction of the
`m`-tuples of neighbourhood ports. -/
theorem eventually_row_rare (m L : ℕ) : ∃ K, ∀ a, K ≤ a → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    TF G → Cap G a → n + 1 = classicalRamsey 3 (a + 1) → ∀ I, Indep G I →
    L ^ 2 * (viol G a m I).card ≤ n ^ m := by
  obtain ⟨K, hK⟩ := ramsey_superlinear (L * m + m * m + 1)
  refine ⟨K, fun a ha n G hT hC hn I hI => ?_⟩
  have h := hK a ha
  have h1 : L * (m * (a + m * m)) ≤ n := by
    have : L * (m * (a + m * m)) + 1 ≤ (L * m + m * m + 1) * (a + (L * m + m * m + 1)) := by
      nlinarith [Nat.zero_le (L * m), Nat.zero_le (m * m), Nat.zero_le (m * m * a),
        Nat.zero_le (L * m * (L * m)), Nat.zero_le (m * m * (m * m)), Nat.zero_le (L * m * (m * m))]
    omega
  have hpos : 0 < n := by
    have : 1 ≤ (L * m + m * m + 1) * (a + (L * m + m * m + 1)) :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have h2 := viol_card (m := m) hT hC hI
  rw [Fintype.card_fin] at h2
  have h3 := Nat.pow_le_pow_left h1 2
  have h4 : 0 < n ^ 2 := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ h4
  calc n ^ 2 * (L ^ 2 * (viol G a m I).card) = L ^ 2 * (n ^ 2 * (viol G a m I).card) := by ring
    _ ≤ L ^ 2 * ((m * (a + m * m)) ^ 2 * n ^ m) := Nat.mul_le_mul_left _ h2
    _ = (L * (m * (a + m * m))) ^ 2 * n ^ m := by ring
    _ ≤ n ^ 2 * n ^ m := Nat.mul_le_mul_right _ h3

open Classical in
/-- **Bounded gaps force unboundedly many near-maximum independent sets.** For all `m, L` and all
large `k`: if `R(3,k+1) - R(3,k) < m` then every extremal graph has at least `L²` independent
sets of size `≥ k + 1 - m`. -/
theorem eventually_many_nearMax (m L : ℕ) : ∃ K, ∀ a, K ≤ a →
    classicalRamsey 3 (a + 2) < classicalRamsey 3 (a + 1) + m →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), TF G → Cap G a → n + 1 = classicalRamsey 3 (a + 1) →
    L ^ 2 ≤ (univ.filter (fun I : Finset (Fin n) => Indep G I ∧ a + 2 ≤ I.card + m)).card := by
  obtain ⟨K, hK⟩ := eventually_row_rare m L
  obtain ⟨K', hK'⟩ := ramsey_superlinear 1
  refine ⟨max K K', fun a ha hgap n G hT hC hn => ?_⟩
  set F := univ.filter (fun I : Finset (Fin n) => Indep G I ∧ a + 2 ≤ I.card + m) with hF
  have hpos : 0 < n := by have := hK' a (le_trans (le_max_right _ _) ha); omega
  have hcov : (univ : Finset (Fin m → Fin n)) ⊆ F.biUnion (fun I => viol G a m I) := by
    intro f _
    obtain ⟨I, hI, hf⟩ := exists_viol hT hC (by rwa [Fintype.card_fin]) hgap f
    exact mem_biUnion.2 ⟨I, mem_filter.2 ⟨mem_univ _, hI, viol_level hf⟩, hf⟩
  have h1 : n ^ m ≤ ∑ I ∈ F, (viol G a m I).card := by
    have := (card_le_card hcov).trans card_biUnion_le
    simpa using this
  have h2 : L ^ 2 * n ^ m ≤ F.card * n ^ m := by
    calc L ^ 2 * n ^ m ≤ L ^ 2 * ∑ I ∈ F, (viol G a m I).card := Nat.mul_le_mul_left _ h1
      _ = ∑ I ∈ F, L ^ 2 * (viol G a m I).card := mul_sum _ _ _
      _ ≤ ∑ _I ∈ F, n ^ m := sum_le_sum (fun I hI =>
          hK a (le_trans (le_max_left _ _) ha) n G hT hC hn I (mem_filter.1 hI).2.1)
      _ = F.card * n ^ m := by simp
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

end Erdos544.Frac
