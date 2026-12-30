module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter

namespace Erdos357ConsecutiveSums

private lemma harmonic_lower (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc (1 : ℝ) / 2
          = (2 ^ m : ℕ) * ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
            push_cast
            field_simp
            ring
        _ = ∑ _k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
              (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_Icc] at hk
            have hkpos : (0 : ℝ) < (k : ℝ) := by
              have : 0 < k := by omega
              exact_mod_cast this
            have hkle : (k : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hk.2
            exact one_div_le_one_div_of_le hkpos hkle
    push_cast
    linarith

private lemma partialDensity_nonneg (S : Set ℕ) (b : ℕ) :
    0 ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma partialDensity_le_one (S : Set ℕ) (b : ℕ) :
    (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ) ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  have hfin : (Set.univ ∩ Set.Iio b).Finite := by
    rw [Set.univ_inter]
    exact Set.finite_lt_nat b
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.inter_subset_right) hfin

private lemma univ_inter_Iio_ncard (b : ℕ) : (Set.univ ∩ Set.Iio b).ncard = b := by
  rw [Set.univ_inter]
  have h : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext x
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

private lemma range_inter_Iio_ncard (A : ℕ → ℕ) (hA : StrictMono A) (b : ℕ) :
    ((Set.range A ∩ Set.univ) ∩ Set.Iio b).ncard =
      ((Finset.range b).filter fun i => A i < b).card := by
  rw [Set.inter_univ]
  have hset : Set.range A ∩ Set.Iio b =
      (((Finset.range b).filter fun i => A i < b).image A : Set ℕ) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, hlt⟩
      exact ⟨i, ⟨lt_of_le_of_lt (hA.id_le i) hlt, hlt⟩, rfl⟩
    · rintro ⟨i, ⟨_, hlt⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hlt⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hA.injective]

theorem main (A : ℕ → ℕ) (hA : StrictMono A)
    (hD : {J : Finset ℕ | (J : Set ℕ).OrdConnected}.InjOn (fun J ↦ ∑ x ∈ J, A x)) :
    atTop.liminf (fun b : ℕ ↦
      ((((Set.range A) ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) /
        ((Set.univ ∩ Set.Iio b).ncard : ℝ)) = 0 := by
  set d : ℕ → ℝ := fun b =>
    ((((Set.range A) ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) / ((Set.univ ∩ Set.Iio b).ncard : ℝ)
  have hd_nonneg : ∀ b, 0 ≤ d b := partialDensity_nonneg (Set.range A)
  have hd_le_one : ∀ b, d b ≤ 1 := partialDensity_le_one (Set.range A)
  have h_bdd : BddAbove {a : ℝ | ∀ᶠ b in atTop, a ≤ d b} := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ha
    exact (hN N le_rfl).trans (hd_le_one N)
  have h_nonempty : {a : ℝ | ∀ᶠ b in atTop, a ≤ d b}.Nonempty :=
    ⟨0, Filter.Eventually.of_forall hd_nonneg⟩
  have hlim_nonneg : 0 ≤ atTop.liminf d := by
    rw [Filter.liminf_eq]
    exact le_csSup h_bdd (Filter.Eventually.of_forall hd_nonneg)
  by_contra hne
  have hlim_pos : 0 < atTop.liminf d := lt_of_le_of_ne hlim_nonneg (Ne.symm hne)
  set α : ℝ := (atTop.liminf d) / 2
  have hα_pos : 0 < α := half_pos hlim_pos
  have hα_lt : α < atTop.liminf d := half_lt_self hlim_pos
  rw [Filter.liminf_eq] at hα_lt
  obtain ⟨a₀, ha₀_mem, hα_lt_a₀⟩ := exists_lt_of_lt_csSup h_nonempty hα_lt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ha₀_mem
  have hα_ev : ∀ b ≥ N₀, α ≤ d b := fun b hb => hα_lt_a₀.le.trans (hN₀ b hb)
  -- Choose K = 2 ^ m so that α * ∑_{L=1}^K 1/L > 2
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / α)
  set K : ℕ := 2 ^ m
  have hK_pos : 1 ≤ K := Nat.one_le_two_pow
  have hharm : (2 : ℝ) < α * ∑ L ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (L : ℝ) := by
    have h1 : (m : ℝ) / 2 ≤ ∑ L ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (L : ℝ) := harmonic_lower m
    have h2 : (4 : ℝ) < α * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hm hα_pos
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
    nlinarith
  -- Choose X large enough
  set X : ℕ := max (K * (N₀ + 1)) (Nat.ceil ((α + (K : ℝ)) * (K : ℝ)) + 2)
  have hX_ge_KN : K * (N₀ + 1) ≤ X := le_max_left _ _
  have hX_gt_err : (α + (K : ℝ)) * (K : ℝ) < (X : ℝ) := by
    have h1 : Nat.ceil ((α + (K : ℝ)) * (K : ℝ)) + 2 ≤ X := le_max_right _ _
    have h2 : (Nat.ceil ((α + (K : ℝ)) * (K : ℝ)) : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil ((α + (K : ℝ)) * (K : ℝ))]
  -- For each L ∈ [1, K], collect indices v with L - 1 ≤ v and A v < X / L
  let S : ℕ → Finset ℕ := fun L =>
    (Finset.range (X / L)).filter (fun v => A v < X / L ∧ L - 1 ≤ v)
  let Pairs : Finset ((_ : ℕ) × ℕ) := (Finset.Icc (1 : ℕ) K).sigma S
  let intervalOf : ((_ : ℕ) × ℕ) → Finset ℕ := fun p => Finset.Icc (p.2 - (p.1 - 1)) p.2
  have hcard_int : ∀ p ∈ Pairs, (intervalOf p).card = p.1 := by
    rintro ⟨L, v⟩ hp
    simp only [Pairs, Finset.mem_sigma, Finset.mem_Icc, S, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hL1, _⟩, _, _, hLv⟩
    dsimp only [intervalOf]
    rw [Nat.card_Icc]
    omega
  have hinj_int : Set.InjOn intervalOf (Pairs : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨L₁, v₁⟩ hp₁ ⟨L₂, v₂⟩ hp₂ heq
    have hL : L₁ = L₂ := by
      have hc1 := hcard_int ⟨L₁, v₁⟩ hp₁
      have hc2 := hcard_int ⟨L₂, v₂⟩ hp₂
      dsimp only at hc1 hc2
      rw [heq] at hc1
      omega
    have hv : v₁ = v₂ := by
      simp only [Pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, S,
        Finset.mem_filter] at hp₁ hp₂
      have hv1_mem : v₁ ∈ intervalOf ⟨L₁, v₁⟩ := by
        simp only [intervalOf, Finset.mem_Icc]
        omega
      have hv2_mem : v₂ ∈ intervalOf ⟨L₂, v₂⟩ := by
        simp only [intervalOf, Finset.mem_Icc]
        omega
      have h12 : v₁ ≤ v₂ := by
        rw [heq] at hv1_mem
        exact (Finset.mem_Icc.mp hv1_mem).2
      have h21 : v₂ ≤ v₁ := by
        rw [← heq] at hv2_mem
        exact (Finset.mem_Icc.mp hv2_mem).2
      omega
    subst hL
    subst hv
    rfl
  have hsum_inj : Set.InjOn (fun p => ∑ x ∈ intervalOf p, A x) (Pairs : Set ((_ : ℕ) × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hord₁ : (intervalOf p₁ : Set ℕ).OrdConnected := by
      simpa [intervalOf] using (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc (p₁.2 - (p₁.1 - 1)) p₁.2))
    have hord₂ : (intervalOf p₂ : Set ℕ).OrdConnected := by
      simpa [intervalOf] using (Set.ordConnected_Icc : Set.OrdConnected (Set.Icc (p₂.2 - (p₂.1 - 1)) p₂.2))
    exact hinj_int hp₁ hp₂ (hD hord₁ hord₂ heq)
  have hsum_maps : Set.MapsTo (fun p => ∑ x ∈ intervalOf p, A x)
      (Pairs : Set ((_ : ℕ) × ℕ)) (Finset.range X : Set ℕ) := by
    rintro ⟨L, v⟩ hp
    simp only [Finset.mem_coe, Finset.mem_range]
    have hc := hcard_int ⟨L, v⟩ hp
    dsimp only at hc
    simp only [Pairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, S,
      Finset.mem_filter] at hp
    rcases hp with ⟨⟨hL1, _⟩, _, hAv, _⟩
    have hle : ∑ x ∈ intervalOf ⟨L, v⟩, A x ≤ L * A v := by
      calc ∑ x ∈ intervalOf ⟨L, v⟩, A x
          ≤ ∑ _x ∈ intervalOf ⟨L, v⟩, A v := by
            refine Finset.sum_le_sum fun x hx => hA.monotone (Finset.mem_Icc.mp hx).2
        _ = (intervalOf ⟨L, v⟩).card * A v := by rw [Finset.sum_const, smul_eq_mul]
        _ = L * A v := by rw [hc]
    have hmul_lt : L * A v < L * (X / L) := Nat.mul_lt_mul_of_pos_left hAv (by omega)
    have hdiv_le : L * (X / L) ≤ X := Nat.mul_div_le X L
    omega
  have hcard_le_X : Pairs.card ≤ X := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hsum_maps hsum_inj
  -- Lower bound Pairs.card
  have hlower_L : ∀ L ∈ Finset.Icc (1 : ℕ) K,
      α * ((X : ℝ) / (L : ℝ)) - α - (L : ℝ) ≤ ((S L).card : ℝ) := by
    intro L hL
    simp only [Finset.mem_Icc] at hL
    set M : ℕ := X / L
    have hM_ge : N₀ ≤ M := by
      have h1 : L * N₀ ≤ K * (N₀ + 1) := by
        calc L * N₀ ≤ K * N₀ := Nat.mul_le_mul_right N₀ hL.2
          _ ≤ K * (N₀ + 1) := Nat.mul_le_mul_left K (Nat.le_succ N₀)
      have h2 : L * N₀ ≤ X := le_trans h1 hX_ge_KN
      exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by rw [mul_comm]; exact h2)
    have hM_real : (X : ℝ) / (L : ℝ) - 1 ≤ (M : ℝ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hlt : X < L * (M + 1) := by
        have := Nat.lt_div_mul_add (a := X) (b := L) (by omega)
        dsimp only [M]
        linarith
      have hltR : (X : ℝ) < (L : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hLpos]
      linarith
    have hfull_eq : ((Finset.range M).filter (fun v => A v < M)).card =
        (((Set.range A) ∩ Set.univ) ∩ Set.Iio M).ncard :=
      (range_inter_Iio_ncard A hA M).symm
    have hdens : α * (M : ℝ) ≤ (((Finset.range M).filter (fun v => A v < M)).card : ℝ) := by
      have hdM := hα_ev M hM_ge
      dsimp only [d] at hdM
      rw [univ_inter_Iio_ncard, ← hfull_eq] at hdM
      by_cases hM0 : M = 0
      · rw [hM0]; simp
      · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
        exact (le_div_iff₀ hMpos).mp hdM
    have hsub : (Finset.range M).filter (fun v => A v < M) ⊆ S L ∪ Finset.range L := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      by_cases hvL : L - 1 ≤ v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, hv.2, hvL⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have hcard_diff : ((Finset.range M).filter (fun v => A v < M)).card ≤ (S L).card + L := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (S L) (Finset.range L)
      rw [Finset.card_range] at h2
      omega
    have hcard_diffR : (((Finset.range M).filter (fun v => A v < M)).card : ℝ) ≤
        ((S L).card : ℝ) + (L : ℝ) := by exact_mod_cast hcard_diff
    nlinarith
  have hsum_lower :
      α * (X : ℝ) * (∑ L ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (L : ℝ)) - (α + (K : ℝ)) * (K : ℝ) ≤
        (Pairs.card : ℝ) := by
    have hPairs : (Pairs.card : ℝ) = ∑ L ∈ Finset.Icc (1 : ℕ) K, ((S L).card : ℝ) := by
      have hNat : Pairs.card = ∑ L ∈ Finset.Icc (1 : ℕ) K, (S L).card :=
        Finset.card_sigma (Finset.Icc (1 : ℕ) K) S
      exact_mod_cast hNat
    rw [hPairs]
    have h1 : ∑ L ∈ Finset.Icc (1 : ℕ) K, (α * ((X : ℝ) / (L : ℝ)) - α - (L : ℝ)) ≤
        ∑ L ∈ Finset.Icc (1 : ℕ) K, ((S L).card : ℝ) :=
      Finset.sum_le_sum hlower_L
    have hcard_IccK : (Finset.Icc (1 : ℕ) K).card = K := by rw [Nat.card_Icc]; omega
    have hL_bound : ∑ L ∈ Finset.Icc (1 : ℕ) K, (L : ℝ) ≤ (K : ℝ) * (K : ℝ) := by
      calc ∑ L ∈ Finset.Icc (1 : ℕ) K, (L : ℝ)
          ≤ ∑ _L ∈ Finset.Icc (1 : ℕ) K, (K : ℝ) := by
            refine Finset.sum_le_sum fun L hL => ?_
            exact_mod_cast (Finset.mem_Icc.mp hL).2
        _ = ((Finset.Icc (1 : ℕ) K).card : ℝ) * (K : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (K : ℝ) * (K : ℝ) := by rw [hcard_IccK]
    have hconst : ∑ _L ∈ Finset.Icc (1 : ℕ) K, α = α * (K : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_IccK, mul_comm]
    have hmain : ∑ L ∈ Finset.Icc (1 : ℕ) K, α * ((X : ℝ) / (L : ℝ)) =
        α * (X : ℝ) * ∑ L ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (L : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => ?_
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hmain, hconst] at h1
    linarith
  have hPairsR : (Pairs.card : ℝ) ≤ (X : ℝ) := by exact_mod_cast hcard_le_X
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := by
      have : 0 < K * (N₀ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos N₀)
      omega
    exact_mod_cast this
  have h2X : 2 * (X : ℝ) < α * (X : ℝ) * ∑ L ∈ Finset.Icc (1 : ℕ) K, (1 : ℝ) / (L : ℝ) := by
    have := mul_lt_mul_of_pos_right hharm hXpos
    linarith
  linarith

end Erdos357ConsecutiveSums
