import Erdos544.RamseyTargetFrontier

/-!
# Erdős 544: `R(3,k) = o(k²)` by counting independent sets, and part ii outside density zero

Self-contained: the averaging argument over all independent sets (Shearer, Alon) replaces the
cited theorem of Ajtai, Komlós and Szemerédi. Neither source target is settled here.
-/

namespace Erdos544.Subq

open Finset SimpleGraph Filter
open Erdos544.Ext Erdos544.Cover Erdos544.Frontier

/-! ## Counting over all independent sets -/

theorem two_sum_powerset {V : Type*} [DecidableEq V] (X : Finset V) :
    2 * ∑ T ∈ X.powerset, T.card = X.card * 2 ^ X.card := by
  induction X using Finset.induction_on with
  | empty => simp
  | insert x X hx ih =>
    rw [sum_powerset_insert hx, card_insert_of_notMem hx]
    have : ∑ T ∈ X.powerset, (insert x T).card = ∑ T ∈ X.powerset, (T.card + 1) :=
      sum_congr rfl fun T hT => card_insert_of_notMem fun h => hx (mem_powerset.1 hT h)
    rw [this, sum_add_distrib, sum_const, card_powerset, smul_eq_mul, mul_one, mul_add, mul_add, ih,
      pow_succ]
    ring

theorem local_ineq {M a x s : ℕ} (ha : M * 2 ^ (4 * M) ≤ a) (hs : 2 * s = x * 2 ^ x) :
    M * (2 ^ x + 1) ≤ a + s := by
  have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  by_cases hx : 4 * M ≤ x
  · have := Nat.mul_le_mul_right (2 ^ x) hx
    nlinarith
  · have h2 : 2 ^ (x + 1) ≤ 2 ^ (4 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : M * (2 ^ x + 1) ≤ M * 2 ^ (4 * M) := Nat.mul_le_mul_left _ (by rw [pow_succ] at h2; omega)
    omega

section count
variable {V : Type*} [Fintype V]

open Classical in
/-- All independent sets. -/
noncomputable def indeps (G : SimpleGraph V) : Finset (Finset V) := univ.filter (Indep G)

open Classical in
/-- The weight `a [v ∈ I] + |N(v) ∩ I|`. -/
noncomputable def wt (G : SimpleGraph V) (a : ℕ) (v : V) (I : Finset V) : ℕ :=
  (if v ∈ I then a else 0) + (I.filter (G.Adj v)).card

open Classical in
/-- On average over all independent sets the weight at `v` is at least `M`. -/
theorem local_average {G : SimpleGraph V} (hG : TF G) {a M : ℕ} (ha : M * 2 ^ (4 * M) ≤ a) (v : V) :
    M * (indeps G).card ≤ ∑ I ∈ indeps G, wt G a v I := by
  let Nv : Finset V := insert v (univ.filter (G.Adj v))
  have hmem : ∀ u, u ∈ Nv ↔ u = v ∨ G.Adj v u := fun u => by simp [Nv]
  have hmaps : ∀ I ∈ indeps G, I \ Nv ∈ (indeps G).image (· \ Nv) :=
    fun I hI => mem_image_of_mem _ hI
  rw [card_eq_sum_card_fiberwise hmaps, mul_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨I₀, hI₀, rfl⟩ := mem_image.1 hS
  set S := I₀ \ Nv with hSdef
  have hSi : Indep G S := indep_subset (mem_filter.1 hI₀).2 sdiff_subset
  have hSv : ∀ u ∈ S, u ≠ v ∧ ¬ G.Adj v u := fun u hu => by
    have := (Finset.mem_sdiff.1 hu).2
    rw [hmem] at this
    push Not at this
    exact this
  let X : Finset V := univ.filter fun u => G.Adj v u ∧ ∀ s ∈ S, ¬ G.Adj u s
  have hX : ∀ u, u ∈ X ↔ G.Adj v u ∧ ∀ s ∈ S, ¬ G.Adj u s := fun u => by simp [X]
  have hXS : ∀ T ⊆ X, Disjoint S T := fun T hT => Finset.disjoint_left.2 fun u hu hu' =>
    (hSv u hu).2 ((hX u).1 (hT hu')).1
  have hvS : v ∉ S := fun h => (hSv v h).1 rfl
  -- the fibre over `S`
  have hfib : (indeps G).filter (fun I => I \ Nv = S) =
      insert (insert v S) (X.powerset.image (S ∪ ·)) := by
    ext I
    simp only [mem_filter, mem_insert, mem_image, mem_powerset, indeps, mem_univ, true_and]
    constructor
    · rintro ⟨hI, hIS⟩
      have hsub : S ⊆ I := hIS ▸ sdiff_subset
      by_cases hv : v ∈ I
      · left
        ext u
        rw [mem_insert]
        constructor
        · intro hu
          by_cases huv : u = v
          · exact .inl huv
          · right
            rw [← hIS, Finset.mem_sdiff, hmem]
            exact ⟨hu, fun h => h.elim huv (hI v hv u hu)⟩
        · rintro (rfl | hu)
          · exact hv
          · exact hsub hu
      · right
        refine ⟨I.filter (G.Adj v), fun u hu => (hX u).2 ⟨(mem_filter.1 hu).2, fun s hs =>
          hI u (mem_filter.1 hu).1 s (hsub hs)⟩, ?_⟩
        ext u
        rw [mem_union, mem_filter]
        constructor
        · rintro (hu | hu)
          · exact hsub hu
          · exact hu.1
        · intro hu
          by_cases h : G.Adj v u
          · exact .inr ⟨hu, h⟩
          · left
            rw [← hIS, Finset.mem_sdiff, hmem]
            exact ⟨hu, fun h' => h'.elim (fun h' => hv (h' ▸ hu)) h⟩
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
          · exact hxy.ne (hx.trans hy.symm)
          · exact (hSv y hy).2 (hx ▸ hxy)
          · exact (hSv x hx).2 (hy ▸ hxy.symm)
          · exact hSi x hx y hy hxy
        · ext u
          rw [Finset.mem_sdiff, mem_insert, hmem]
          constructor
          · rintro ⟨rfl | h, h'⟩
            · exact absurd (.inl rfl) h'
            · exact h
          · exact fun h => ⟨.inr h, fun h' => h'.elim (hSv u h).1 (hSv u h).2⟩
      · refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
          · exact hSi x hx y hy hxy
          · exact ((hX y).1 (hT hy)).2 x hx hxy.symm
          · exact ((hX x).1 (hT hx)).2 y hy hxy
          · exact hG v x y ((hX x).1 (hT hx)).1 hxy ((hX y).1 (hT hy)).1
        · ext u
          rw [Finset.mem_sdiff, mem_union, hmem]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact h
            · exact absurd (.inr ((hX u).1 (hT h)).1) h'
          · exact fun h => ⟨.inl h, fun h' => h'.elim (hSv u h).1 (hSv u h).2⟩
  have hinj : Set.InjOn (S ∪ ·) (X.powerset : Set (Finset V)) := by
    intro T hT T' hT' h
    have h1 := hXS T (mem_powerset.1 (mem_coe.1 hT))
    have h2 := hXS T' (mem_powerset.1 (mem_coe.1 hT'))
    have h3 : (S ∪ T) \ S = (S ∪ T') \ S := by simp only at h; rw [h]
    rwa [union_sdiff_cancel_left h1, union_sdiff_cancel_left h2] at h3
  have hnot : insert v S ∉ X.powerset.image (S ∪ ·) := by
    intro h
    obtain ⟨T, hT, h⟩ := mem_image.1 h
    have hv : v ∈ S ∪ T := h ▸ mem_insert_self v S
    rcases mem_union.1 hv with hv | hv
    · exact hvS hv
    · exact SimpleGraph.irrefl _ ((hX v).1 (mem_powerset.1 hT hv)).1
  rw [hfib, card_insert_of_notMem hnot, sum_insert hnot, card_image_of_injOn hinj, card_powerset,
    sum_image hinj]
  have h1 : a ≤ wt G a v (insert v S) := by simp [wt]
  have h2 : ∑ T ∈ X.powerset, T.card ≤ ∑ T ∈ X.powerset, wt G a v (S ∪ T) := by
    refine sum_le_sum fun T hT => ?_
    refine le_trans (card_le_card fun u hu => ?_) (Nat.le_add_left _ _)
    exact mem_filter.2 ⟨mem_union_right _ hu, ((hX u).1 (mem_powerset.1 hT hu)).1⟩
  have h3 := local_ineq ha (two_sum_powerset X)
  omega

/-- **Finite subquadratic bound.** A triangle-free graph with independence number at most `a` and
`a ≥ M 2^(4M)` has at most `2a²/M` vertices. -/
theorem card_mul_le {G : SimpleGraph V} (hG : TF G) {a M : ℕ} (hC : Cap G a)
    (ha : M * 2 ^ (4 * M) ≤ a) : M * Fintype.card V ≤ 2 * a ^ 2 := by
  classical
  have hdeg : ∀ u, (univ.filter fun v => G.Adj v u).card ≤ a := fun u => hC _ (by
    intro x hx y hy hxy
    exact hG u x y (mem_filter.1 hx).2.symm hxy (mem_filter.1 hy).2.symm)
  have hrow : ∀ I ∈ indeps G, ∑ v, wt G a v I ≤ 2 * a ^ 2 := by
    intro I hI
    have hIa := hC I (mem_filter.1 hI).2
    have h1 : ∑ v, (I.filter (G.Adj v)).card = ∑ u ∈ I, (univ.filter fun v => G.Adj v u).card := by
      simp only [card_filter]
      exact sum_comm
    have h2 : ∑ u ∈ I, (univ.filter fun v => G.Adj v u).card ≤ I.card * a :=
      (sum_le_sum fun u _ => hdeg u).trans (by simp)
    have h3 : ∑ v, (if v ∈ I then a else 0) = I.card * a := by simp
    have h4 : ∑ v, wt G a v I = I.card * a + ∑ v, (I.filter (G.Adj v)).card := by
      rw [← h3, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by unfold wt; congr
    rw [h4, h1]
    nlinarith [Nat.mul_le_mul_right a hIa]
  have h1 : ∑ v : V, M * (indeps G).card ≤ ∑ v : V, ∑ I ∈ indeps G, wt G a v I :=
    sum_le_sum fun v _ => local_average hG ha v
  rw [sum_comm] at h1
  have h2 := h1.trans (sum_le_sum hrow)
  simp only [sum_const, smul_eq_mul, card_univ] at h2
  have hpos : 0 < (indeps G).card := card_pos.2 ⟨∅, mem_filter.2 ⟨mem_univ _, indep_empty⟩⟩
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (indeps G).card * (M * Fintype.card V) = Fintype.card V * (M * (indeps G).card) := by ring
    _ ≤ _ := h2

end count

/-- **`R(3,k) = o(k²)`**, natural-number form, without any cited theorem. -/
theorem ramsey_subquadratic (M : ℕ) : ∃ K, ∀ k, K ≤ k → M * classicalRamsey 3 k ≤ k ^ 2 := by
  refine ⟨4 * M * 2 ^ (4 * (4 * M)) + 2 * M + 2, fun k hk => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨n, G, h1, h2, h3⟩ := exists_critical a
  have h4 := card_mul_le (M := 4 * M) h1 h2 (by omega)
  rw [Fintype.card_fin] at h4
  rw [← h3]
  have h5 : M ≤ a := by
    have := Nat.zero_le (4 * M * 2 ^ (4 * (4 * M)))
    omega
  nlinarith

theorem ramsey_zero : classicalRamsey 3 0 = 0 := by
  unfold classicalRamsey graphRamsey
  exact Nat.sInf_eq_zero.2 (.inl fun C => .inr ((kl_iff C 0).2 ⟨∅, indep_empty, rfl⟩))

/-! ## Consecutive gaps -/

/-- The difference in the source statement. -/
noncomputable def gapR (k : ℕ) : ℝ := (classicalRamsey 3 (k + 1) : ℝ) - classicalRamsey 3 k

theorem gapR_nonneg (k : ℕ) : 0 ≤ gapR k := by
  unfold gapR
  rcases k with _ | a
  · rw [ramsey_zero]; simp
  · have : (classicalRamsey 3 (a + 1) : ℝ) ≤ classicalRamsey 3 (a + 2) := by
      exact_mod_cast ramsey_mono a
    exact sub_nonneg.2 this

theorem sum_gapR (N : ℕ) : ∑ k ∈ range N, gapR k = classicalRamsey 3 N := by
  unfold gapR
  rw [sum_range_sub (fun k => (classicalRamsey 3 k : ℝ)), ramsey_zero]
  simp

theorem ramsey_le_eps {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (classicalRamsey 3 N : ℝ) ≤ η * N ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  obtain ⟨K, hK⟩ := ramsey_subquadratic M
  filter_upwards [eventually_ge_atTop K] with N hN
  have h1 : (M : ℝ) * classicalRamsey 3 N ≤ (N : ℝ) ^ 2 := by exact_mod_cast hK N hN
  have h2 : 1 < η * M := by
    have := mul_lt_mul_of_pos_left hM hη
    rwa [mul_one_div_cancel hη.ne'] at this
  have h3 : (0 : ℝ) ≤ classicalRamsey 3 N := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]

open Classical in
/-- Few indices below `N` have a gap of at least `t`. -/
theorem count_mul_le (N : ℕ) (t : ℝ) :
    (((range N).filter fun k => t ≤ gapR k).card : ℝ) * t ≤ classicalRamsey 3 N := by
  rw [← sum_gapR, ← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun k hk => (mem_filter.1 hk).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => gapR_nonneg k)

open Classical in
/-- **Part ii outside a set of density zero.** For all `ε, δ > 0` and all large `N`, at most `δ N`
of the `k < N` have `R(3,k+1) - R(3,k) > ε k`. -/
theorem partII_density {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop,
    (((range N).filter fun k : ℕ => ε * k < gapR k).card : ℝ) ≤ δ * N := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / δ)
  filter_upwards [ramsey_le_eps (show 0 < ε * δ ^ 2 / 8 by positivity),
    eventually_ge_atTop (N₁ + 1)] with N hN hN'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h4 : 4 ≤ δ * N := by
    have h : (4 / δ) < N := hN₁.trans (by exact_mod_cast (show N₁ < N by omega))
    rw [div_lt_iff₀ hδ] at h
    linarith
  set t := ε * (δ * N / 2) with ht
  have htpos : 0 < t := by positivity
  let m := ⌊δ * N / 2⌋₊
  have hsub : (range N).filter (fun k : ℕ => ε * k < gapR k) ⊆
      range (m + 1) ∪ (range N).filter fun k => t ≤ gapR k := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    by_cases hkm : k < m + 1
    · exact mem_union_left _ (mem_range.2 hkm)
    · refine mem_union_right _ (mem_filter.2 ⟨h1, ?_⟩)
      have h3 : δ * N / 2 < k := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast not_lt.1 hkm)
      exact ((mul_le_mul_iff_right₀ hε).2 h3.le).trans h2.le
  have h1 : (((range N).filter fun k : ℕ => ε * k < gapR k).card : ℝ) ≤
      (m + 1) + ((range N).filter fun k => t ≤ gapR k).card := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at this
    exact_mod_cast this
  have h2 : (m : ℝ) ≤ δ * N / 2 := Nat.floor_le (by positivity)
  have h3 : (((range N).filter fun k => t ≤ gapR k).card : ℝ) ≤ δ * N / 4 := by
    have h := (count_mul_le N t).trans hN
    have h' : ε * δ ^ 2 / 8 * (N : ℝ) ^ 2 = δ * N / 4 * t := by rw [ht]; ring
    rw [h'] at h
    exact le_of_mul_le_mul_right h htpos
  linarith

/-- In particular the ratio is below any `ε` infinitely often. -/
theorem frequently_small_gap {ε : ℝ} (hε : 0 < ε) : ∃ᶠ k : ℕ in atTop, gapR k ≤ ε * k := by
  classical
  intro hev
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  obtain ⟨N, h1, h2⟩ := ((partII_density hε (show (0 : ℝ) < 1 / 2 by norm_num)).and
    (eventually_ge_atTop (2 * K + 1))).exists
  have h3 : (range N).filter (fun k => K ≤ k) ⊆ (range N).filter fun k : ℕ => ε * k < gapR k :=
    fun k hk => mem_filter.2 ⟨(mem_filter.1 hk).1, not_le.1 (hK k (mem_filter.1 hk).2)⟩
  have h4 : N - K ≤ ((range N).filter (fun k => K ≤ k)).card := by
    have : (Ico K N) ⊆ (range N).filter (fun k => K ≤ k) := fun k hk =>
      mem_filter.2 ⟨mem_range.2 (mem_Ico.1 hk).2, (mem_Ico.1 hk).1⟩
    simpa using card_le_card this
  have h5 : N ≤ ((range N).filter fun k : ℕ => ε * k < gapR k).card + K := by
    have := card_le_card h3
    omega
  have h6 : (N : ℝ) ≤ ((range N).filter fun k : ℕ => ε * k < gapR k).card + K := by exact_mod_cast h5
  have h7 : (2 : ℝ) * K + 1 ≤ N := by exact_mod_cast h2
  linarith

/-- **Window averages.** For all `ε, δ > 0`, all large `k` and every `h` with `δ k ≤ h ≤ k`,
the mean of the `h` gaps starting at `k` is at most `ε k`. -/
theorem window_average {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, ∀ h : ℕ,
    δ * k ≤ h → h ≤ k → (classicalRamsey 3 (k + h) : ℝ) - classicalRamsey 3 k ≤ ε * k * h := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (ramsey_le_eps (show 0 < ε * δ / 4 by positivity))
  filter_upwards [eventually_ge_atTop K] with k hk h h1 h2
  have h3 := hK (k + h) (by omega)
  have h4 : (0 : ℝ) ≤ classicalRamsey 3 k := Nat.cast_nonneg _
  have h5 : (h : ℝ) ≤ k := by exact_mod_cast h2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  push_cast at h3
  have h6 : ((k : ℝ) + h) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
  have h7 : ε * δ / 4 * ((k : ℝ) + h) ^ 2 ≤ ε * δ / 4 * (4 * (k : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h6 (by positivity)
  have h8 : ε * k * (δ * k) ≤ ε * k * h := mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-! ## The exact remaining statement for part ii -/

open Classical in
/-- `G_NO_ISOLATED_JUMPS`: a gap `≥ ε k` at `k` comes with `≥ c k` indices `j < 2k` of gap
`≥ c k`. -/
def G_NO_ISOLATED_JUMPS : Prop := ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
  ε * k < gapR k → c * k ≤ (((range (2 * k)).filter fun j => c * k ≤ gapR j).card : ℝ)

/-- Part ii is *equivalent* to the absence of isolated linear jumps. This locates the difficulty;
it discharges nothing. -/
theorem partII_iff_no_isolated_jumps : ErdosPartII ↔ G_NO_ISOLATED_JUMPS := by
  classical
  have hiff : ErdosPartII ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, gapR k ≤ ε * k := by
    rw [partII_iff]
    refine forall_congr' fun ε => forall_congr' fun _ => eventually_congr (.of_forall fun k => ?_)
    unfold gapR
    constructor <;> intro h <;> linarith
  rw [hiff]
  constructor
  · intro h ε hε
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [h ε hε] with k hk hk'
    exact absurd hk (not_le.2 hk')
  · intro h ε hε
    obtain ⟨c, hc, hev⟩ := h ε hε
    have h2 := (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num)).eventually
      (ramsey_le_eps (show 0 < c ^ 2 / 8 by positivity))
    filter_upwards [hev, h2, eventually_ge_atTop 1] with k hk hR hk1
    by_contra hlt
    have h3 := hk (not_le.1 hlt)
    have h4 := count_mul_le (2 * k) (c * k)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h5 : c * k * (c * k) ≤ c ^ 2 / 8 * ((2 * k : ℕ) : ℝ) ^ 2 :=
      ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans h4).trans hR
    push_cast at h5
    nlinarith [show 0 < c ^ 2 * (k : ℝ) ^ 2 by positivity]

end Erdos544.Subq

#print axioms Erdos544.Subq.card_mul_le
#print axioms Erdos544.Subq.ramsey_subquadratic
#print axioms Erdos544.Subq.partII_density
#print axioms Erdos544.Subq.frequently_small_gap
#print axioms Erdos544.Subq.window_average
#print axioms Erdos544.Subq.partII_iff_no_isolated_jumps
