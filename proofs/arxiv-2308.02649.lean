import OMAStatements.S_arxiv_2308_02649
import Mathlib

-- Credit: @Oceanswave

namespace OMA.P_arxiv_2308_02649

open OMA.S_arxiv_2308_02649

private lemma sum_eq_sum_pairs {n : ℕ} (f : Fin (2 * n) → ℤ) :
    ∑ x : Fin (2 * n), f x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n) => (j : ℕ) < n), (f j + f (Fin.rev j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * n) => (j : ℕ) < n) f]
  rw [Finset.sum_add_distrib]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
    omega
  · intro j1 _ j2 _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
    have := j.isLt
    omega
  · intro _ _
    rfl

private lemma ne_rev_self {n : ℕ} (x : Fin (2 * n)) : x ≠ Fin.rev x := by
  intro h
  have hv : (x : ℕ) = (Fin.rev x : ℕ) := congrArg Fin.val h
  rw [Fin.val_rev] at hv
  have := x.isLt
  omega

end OMA.P_arxiv_2308_02649

open OMA.P_arxiv_2308_02649 OMA.S_arxiv_2308_02649 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  suffices hrev : σ (Fin.rev i) = Fin.rev (σ i) by
    have hv : (σ (Fin.rev i) : ℕ) = (Fin.rev (σ i) : ℕ) := congrArg Fin.val hrev
    rw [Fin.val_rev] at hv
    have hlt := (σ i).isLt
    omega
  by_contra hne
  set a : Fin (2 * n) := σ i
  set b : Fin (2 * n) := σ (Fin.rev i)
  have ha_rev : a ≠ Fin.rev a := ne_rev_self a
  have hb_rev : b ≠ Fin.rev b := ne_rev_self b
  have hab : a ≠ b := fun h => ne_rev_self i (σ.injective h)
  have hba_rev : b ≠ Fin.rev a := hne
  have hab_rev : a ≠ Fin.rev b := fun h => hba_rev (by rw [h, Fin.rev_rev])
  let μ : Fin (2 * n) → ℤ := fun x =>
    if x = a ∨ x = b then 1 else if x = Fin.rev a ∨ x = Fin.rev b then -1 else 0
  have hμ_a : μ a = 1 := if_pos (Or.inl rfl)
  have hμ_b : μ b = 1 := if_pos (Or.inr rfl)
  have hμ_ra : μ (Fin.rev a) = -1 := by
    dsimp only [μ]
    rw [if_neg (by rintro (h | h); exact ha_rev h.symm; exact hba_rev h.symm),
      if_pos (Or.inl rfl)]
  have hμ_rb : μ (Fin.rev b) = -1 := by
    dsimp only [μ]
    rw [if_neg (by rintro (h | h); exact hab_rev h.symm; exact hb_rev h.symm),
      if_pos (Or.inr rfl)]
  have hμ_pair : ∀ j : Fin (2 * n), μ j + μ (Fin.rev j) = 0 := by
    intro j
    by_cases h1 : j = a
    · rw [h1, hμ_a, hμ_ra]; ring
    · by_cases h2 : j = b
      · rw [h2, hμ_b, hμ_rb]; ring
      · by_cases h3 : j = Fin.rev a
        · rw [h3, Fin.rev_rev, hμ_ra, hμ_a]; ring
        · by_cases h4 : j = Fin.rev b
          · rw [h4, Fin.rev_rev, hμ_rb, hμ_b]; ring
          · have hj0 : μ j = 0 := by
              dsimp only [μ]
              rw [if_neg (by rintro (h | h); exact h1 h; exact h2 h),
                if_neg (by rintro (h | h); exact h3 h; exact h4 h)]
            have hrj0 : μ (Fin.rev j) = 0 := by
              dsimp only [μ]
              rw [if_neg (by
                    rintro (h | h)
                    · exact h3 (by rw [← h, Fin.rev_rev])
                    · exact h4 (by rw [← h, Fin.rev_rev])),
                if_neg (by
                    rintro (h | h)
                    · exact h1 (Fin.rev_injective h)
                    · exact h2 (Fin.rev_injective h))]
            rw [hj0, hrj0, add_zero]
  have hμ_mem : μ ∈ X0 n := ⟨0, fun j _ => hμ_pair j⟩
  obtain ⟨w, hw⟩ := hσ μ hμ_mem
  have hw2 : w = 2 := by
    have hwi := hw i hi
    unfold act at hwi
    change μ a + μ b = w at hwi
    rw [hμ_a, hμ_b] at hwi
    omega
  set S := Finset.univ.filter (fun j : Fin (2 * n) => (j : ℕ) < n)
  have hsum0 : ∑ x : Fin (2 * n), μ x = 0 := by
    rw [sum_eq_sum_pairs]
    exact Finset.sum_eq_zero fun j _ => hμ_pair j
  have hsum_act : ∑ x : Fin (2 * n), μ (σ x) = (S.card : ℤ) * 2 := by
    rw [sum_eq_sum_pairs]
    have hstep : ∑ j ∈ S, (μ (σ j) + μ (σ (Fin.rev j))) = ∑ _j ∈ S, (2 : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hwj := hw j (Finset.mem_filter.mp hj).2
      unfold act at hwj
      omega
    rw [hstep, Finset.sum_const, nsmul_eq_mul]
  rw [Equiv.sum_comp σ μ, hsum0] at hsum_act
  have hSpos : 0 < S.card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  omega
