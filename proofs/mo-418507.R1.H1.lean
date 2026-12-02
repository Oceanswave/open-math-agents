import OMAReductions.R_mo_418507_R1

-- Credit: @Oceanswave

/-!
# Proof of `mo-418507.R1.H1`

For two columns and `i = 2m` ones with `2m + 1 ≤ k`, every matrix in `A k 2 (2m)` has identical
columns, giving `(A k 2 (2m)).card ≤ k.choose m`. Choosing `a` ones in column `0` and `b` ones in
column `1` with `a, b` even and `a + b = 2m` injects `k.choose a * k.choose b` matrices into
`B k 2 (2m)`. Setting `(a, b) = (m, m)` for `m` even and `(m - 1, m + 1)` for `m` odd finishes.
-/

namespace OMA.P_mo_418507_R1_H1

open OMA.S_mo_418507

private lemma row_eq_singleton_absurd {k : ℕ} {S : Finset (Fin k × Fin 2)} {r : Fin k} {c₀ c₁ : Fin 2}
    (hne : c₀ ≠ c₁) (he : Even (S.filter (fun p => p.1 = r)).card)
    (h0 : (r, c₀) ∈ S) (h1 : (r, c₁) ∉ S) : False := by
  have hT : S.filter (fun p => p.1 = r) = {(r, c₀)} := by
    ext ⟨r', c⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hp, rfl⟩
      have hc : c = c₀ ∨ c = c₁ := by fin_cases c <;> fin_cases c₀ <;> fin_cases c₁ <;> simp_all
      exact ⟨rfl, hc.resolve_right fun h => h1 (h ▸ hp)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨h0, rfl⟩
  obtain ⟨t, ht⟩ := he
  rw [hT, Finset.card_singleton] at ht
  omega

private lemma card_A_le (k m : ℕ) : (A k 2 (m + m)).card ≤ k.choose m := by
  let f : Finset (Fin k × Fin 2) → Finset (Fin k) :=
    fun S => (S.filter (fun p => p.2 = 0)).image Prod.fst
  have hprod : ∀ S ∈ A k 2 (m + m), S = f S ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro S hS
    have hrows := (Finset.mem_filter.mp hS).2
    have hrow (r : Fin k) : (r, (0 : Fin 2)) ∈ S ↔ (r, (1 : Fin 2)) ∈ S :=
      ⟨fun h0 => Classical.byContradiction fun h1 => row_eq_singleton_absurd (by decide) (hrows r) h0 h1,
       fun h1 => Classical.byContradiction fun h0 => row_eq_singleton_absurd (by decide) (hrows r) h1 h0⟩
    ext ⟨r, c⟩
    simp only [f, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_image, Finset.mem_filter]
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    constructor
    · intro hrc
      refine ⟨(r, (0 : Fin 2)), ⟨?_, rfl⟩, rfl⟩
      rcases hc with rfl | rfl
      · exact hrc
      · exact (hrow r).mpr hrc
    · rintro ⟨⟨r', c'⟩, ⟨hmem, hc'⟩, hr'⟩
      dsimp only at hc' hr'
      subst hc'; subst hr'
      rcases hc with rfl | rfl
      · exact hmem
      · exact (hrow r').mp hmem
  have hle : (A k 2 (m + m)).card ≤ ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    apply Finset.card_le_card_of_injOn f
    · intro S hS
      rw [Finset.mem_coe] at hS ⊢
      have hScard : S.card = m + m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have hcard : (f S).card = m := by
        have h1 := congrArg Finset.card (hprod S hS)
        rw [hScard, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
        omega
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    · intro S₁ hS₁ S₂ hS₂ hfeq
      rw [Finset.mem_coe] at hS₁ hS₂
      rw [hprod S₁ hS₁, hprod S₂ hS₂, hfeq]
  simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hle

private lemma card_B_ge (k m a b : ℕ) (ha : Even a) (hb : Even b) (hab : a + b = m + m) :
    k.choose a * k.choose b ≤ (B k 2 (m + m)).card := by
  let T := ((Finset.univ : Finset (Fin k)).powersetCard a) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard b)
  let g : Finset (Fin k) × Finset (Fin k) → Finset (Fin k × Fin 2) :=
    fun p => p.1 ×ˢ {(0 : Fin 2)} ∪ p.2 ×ˢ {(1 : Fin 2)}
  have hdisj (U V : Finset (Fin k)) : Disjoint (U ×ˢ {(0 : Fin 2)}) (V ×ˢ {(1 : Fin 2)}) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 =>
      absurd ((Finset.mem_singleton.mp (Finset.mem_product.mp hp1).2).symm.trans
        (Finset.mem_singleton.mp (Finset.mem_product.mp hp2).2)) (by decide)
  have hfilt (U V : Finset (Fin k)) (j : Fin 2) :
      (g (U, V)).filter (fun p => p.2 = j) = (if j = 0 then U else V) ×ˢ {j} := by
    ext ⟨r, c⟩
    simp only [g, Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_singleton]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · simp only [ite_true]
      constructor
      · rintro ⟨⟨hr, hc⟩ | ⟨_, hc⟩, hc0⟩
        · exact ⟨hr, hc⟩
        · exact absurd (hc.symm.trans hc0) (by decide)
      · rintro ⟨hr, hc⟩
        exact ⟨Or.inl ⟨hr, hc⟩, hc⟩
    · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
      constructor
      · rintro ⟨⟨_, hc⟩ | ⟨hr, hc⟩, hc1⟩
        · exact absurd (hc.symm.trans hc1) (by decide)
        · exact ⟨hr, hc⟩
      · rintro ⟨hr, hc⟩
        exact ⟨Or.inr ⟨hr, hc⟩, hc⟩
  have hle : T.card ≤ (B k 2 (m + m)).card := by
    apply Finset.card_le_card_of_injOn g
    · rintro ⟨U, V⟩ hUV
      rw [Finset.mem_coe] at hUV ⊢
      obtain ⟨hU, hV⟩ := Finset.mem_product.mp hUV
      have hUcard : U.card = a := (Finset.mem_powersetCard.mp hU).2
      have hVcard : V.card = b := (Finset.mem_powersetCard.mp hV).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · dsimp only [g]
        rw [Finset.card_union_of_disjoint (hdisj U V), Finset.card_product, Finset.card_product,
          Finset.card_singleton, Finset.card_singleton, mul_one, mul_one, hUcard, hVcard, hab]
      · intro c
        rw [hfilt U V c, Finset.card_product, Finset.card_singleton, mul_one]
        split_ifs
        · simpa [hUcard] using ha
        · simpa [hVcard] using hb
    · rintro ⟨U₁, V₁⟩ _ ⟨U₂, V₂⟩ _ heq
      have hproj (j : Fin 2) : (if j = 0 then U₁ else V₁) = (if j = 0 then U₂ else V₂) := by
        have hf := congrArg (fun S => S.filter (fun p => p.2 = j)) heq
        rw [hfilt U₁ V₁ j, hfilt U₂ V₂ j] at hf
        ext r
        simpa using iff_of_eq (congrArg (fun S => (r, j) ∈ S) hf)
      exact Prod.ext (by simpa using hproj 0) (by simpa [show (1 : Fin 2) ≠ 0 by decide] using hproj 1)
  simpa [T, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hle

lemma two_col : OMA.R_mo_418507_R1.H1 := by
  intro k i _ he hi
  obtain ⟨m, rfl⟩ := he
  refine (card_A_le k m).trans ?_
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hpos : 0 < k.choose (r + r) := Nat.choose_pos (by omega)
    have h1 : k.choose (r + r) ≤ k.choose (r + r) * k.choose (r + r) := by
      simpa using Nat.mul_le_mul_right (k.choose (r + r)) (Nat.succ_le_of_lt hpos)
    exact h1.trans (card_B_ge k (r + r) (r + r) (r + r) ⟨r, rfl⟩ ⟨r, rfl⟩ rfl)
  · have hpos : 0 < k.choose (2 * r) := Nat.choose_pos (by omega)
    have hstep : k.choose (2 * r + 1) ≤ k.choose (2 * r + 1 + 1) := by
      have heq := Nat.choose_succ_right_eq k (2 * r + 1)
      have hle : k.choose (2 * r + 1) * (2 * r + 1 + 1) ≤
          k.choose (2 * r + 1) * (k - (2 * r + 1)) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right (hle.trans_eq heq.symm) (Nat.succ_pos _)
    have h1 : k.choose (2 * r + 1) ≤ k.choose (2 * r) * k.choose (2 * r + 1) := by
      simpa using Nat.mul_le_mul_right (k.choose (2 * r + 1)) (Nat.succ_le_of_lt hpos)
    exact (h1.trans (Nat.mul_le_mul_left _ hstep)).trans
      (card_B_ge k (2 * r + 1) (2 * r) (2 * r + 1 + 1) ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by omega))

end OMA.P_mo_418507_R1_H1

theorem OMA.solution : OMA.R_mo_418507_R1.H1 :=
  OMA.P_mo_418507_R1_H1.two_col
