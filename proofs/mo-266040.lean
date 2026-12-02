import OMAStatements.S_mo_266040
import Mathlib

-- Credit: @Oceanswave

open Filter
open scoped Topology

namespace OMA.P_mo_266040

open OMA.S_mo_266040

private lemma admitsEmbedding_card_pow (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    admitsEmbedding G A n (Fintype.card A ^ n) := by
  let : TopologicalSpace A := ⊥
  let : TopologicalSpace (Fin (Fintype.card A ^ n)) := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : DiscreteTopology (Fin n → A) := Finite.instDiscreteTopology
  let e : (Fin n → A) ≃ Fin (Fintype.card A ^ n) :=
    (Fintype.equivFin (Fin n → A)).trans
      (finCongr (by simp only [Fintype.card_fun, Fintype.card_fin]))
  refine ⟨fun x h => e (fun i => x i h), ?_, ?_, fun _ _ _ => rfl⟩
  · exact continuous_pi fun h =>
      (continuous_of_discreteTopology (f := ⇑e)).comp
        (continuous_pi fun i => (continuous_apply h).comp (continuous_apply i))
  · intro x y hxy
    funext i h
    exact congrFun (e.injective (congrFun hxy h)) i

private lemma card_pow_le_of_admitsEmbedding (G A : Type*) [Group G] [Fintype A] (n k : ℕ)
    (h : admitsEmbedding G A n k) : Fintype.card A ^ n ≤ k := by
  rcases h with ⟨f, _, hfinj, heq⟩
  let φ : (Fin n → A) → Fin k := fun c => f (fun i _ => c i) 1
  have hφinj : Function.Injective φ := by
    intro c₁ c₂ hφ
    have hf : f (fun i _ => c₁ i) = f (fun i _ => c₂ i) := by
      funext h
      have h1 := heq h⁻¹ (fun i _ => c₁ i) 1
      have h2 := heq h⁻¹ (fun i _ => c₂ i) 1
      simp only [inv_inv, mul_one] at h1 h2
      exact h1.symm.trans (hφ.trans h2)
    funext i
    exact congrFun (congrFun (hfinj hf) i) 1
  have hle := Fintype.card_le_of_injective φ hφinj
  simpa only [Fintype.card_fun, Fintype.card_fin] using hle

private lemma alphabetSize_eq (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    alphabetSize G A n = Fintype.card A ^ n := by
  have hmem : Fintype.card A ^ n ∈ {k | admitsEmbedding G A n k} :=
    admitsEmbedding_card_pow G A n
  exact le_antisymm (Nat.sInf_le hmem)
    (card_pow_le_of_admitsEmbedding G A n _ (Nat.sInf_mem ⟨_, hmem⟩))

end OMA.P_mo_266040

open OMA.P_mo_266040 OMA.S_mo_266040 in
theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [alphabetSize_eq G A n, Nat.cast_pow]
  exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg (Fintype.card A)) (by omega)).symm
