import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

/-!
Sets `A = Set.range f`, lifts the strictly-ordered index cube-collision avoidance along `StrictMono f`
to the full unordered 4-variable Sidon condition on `A`, and derives `N ≤ (4 * K) * |(range N).filter (· ∈ A)|`
for all `N ≥ max (2 * K * K₀ + 2 * K) (2 * K)` by mapping `Finset.range (N / (2 * K))` injectively
into `(Finset.range N).filter (· ∈ A)`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

private lemma cube_inj_nat_ii {x y : ℕ} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0); omega
  · rfl
  · have := Nat.pow_lt_pow_left hgt (by decide : 3 ≠ 0); omega

private lemma ordered_idx_cube_no_coll {f : ℕ → ℕ} (hf : StrictMono f)
    (hord : ∀ i j k l : ℕ, i < k → k ≤ l → l < j → (f i) ^ 3 + (f j) ^ 3 ≠ (f k) ^ 3 + (f l) ^ 3)
    {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (hsum : (f i) ^ 3 + (f j) ^ 3 = (f k) ^ 3 + (f l) ^ 3) :
    f i = f k ∧ f j = f l := by
  rcases lt_trichotomy i k with hik | rfl | hki
  · exfalso
    have hlj : l < j := by
      by_contra hle
      push Not at hle
      have h1 : (f i) ^ 3 < (f k) ^ 3 := Nat.pow_lt_pow_left (hf hik) (by decide : 3 ≠ 0)
      have h2 : (f j) ^ 3 ≤ (f l) ^ 3 := Nat.pow_le_pow_left (hf.monotone hle) 3
      omega
    exact hord i j k l hik hkl hlj hsum
  · exact ⟨rfl, cube_inj_nat_ii (by omega)⟩
  · exfalso
    have hjl : j < l := by
      by_contra hle
      push Not at hle
      have h1 : (f k) ^ 3 < (f i) ^ 3 := Nat.pow_lt_pow_left (hf hki) (by decide : 3 ≠ 0)
      have h2 : (f l) ^ 3 ≤ (f j) ^ 3 := Nat.pow_le_pow_left (hf.monotone hle) 3
      omega
    exact hord k l i j hki hij hjl hsum.symm

end OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 := by
  classical
  rintro ⟨f, hf, hord, K, K₀, hK1, hlin⟩
  refine ⟨Set.range f, ?_, 4 * K, 2 * K * K₀ + 2 * K, by omega, fun N hN => ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hsum
    rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
    · left; exact OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.ordered_idx_cube_no_coll hf hord hij hkl hsum
    · right
      have := OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.ordered_idx_cube_no_coll hf hord hij hlk (by omega)
      exact ⟨this.1, this.2⟩
    · right
      have := OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.ordered_idx_cube_no_coll hf hord hji hkl (by omega)
      exact ⟨this.2, this.1⟩
    · left
      have := OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.ordered_idx_cube_no_coll hf hord hji hlk (by omega)
      exact ⟨this.2, this.1⟩
  · let m : ℕ := N / (2 * K)
    have h2K_pos : 0 < 2 * K := by omega
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le h2K_pos).mpr (by nlinarith)
    have hsub : (Finset.range m).image f ⊆ (Finset.range N).filter (· ∈ Set.range f) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjm : j < m := Finset.mem_range.mp hj
      have hfj_lt : f j < N := by
        by_cases hjK₀ : K₀ ≤ j
        · have h1 := hlin j hjK₀
          have h2 : K * j < K * m := Nat.mul_lt_mul_of_pos_left hjm (by omega)
          have h3 : 2 * K * m ≤ N := Nat.mul_div_le N (2 * K)
          nlinarith
        · have h1 : f j ≤ f K₀ := hf.monotone (by omega)
          have h2 := hlin K₀ le_rfl
          nlinarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfj_lt, ⟨j, rfl⟩⟩
    have hm_le : m ≤ ((Finset.range N).filter (· ∈ Set.range f)).card := by
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
    have hN_lt : N < 2 * K * (m + 1) := by
      have hdm := Nat.div_add_mod N (2 * K)
      have hmod := Nat.mod_lt N h2K_pos
      have hmul : 2 * K * (m + 1) = 2 * K * m + 2 * K := by ring
      dsimp only [m] at hmul ⊢
      omega
    nlinarith
