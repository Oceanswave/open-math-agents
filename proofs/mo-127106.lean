import OMAStatements.S_mo_127106
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_127106 (x y w c)

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1
  have hφx : φ x = Multiplicative.ofAdd (1 : ℤ) := by
    simp [φ, x]
  have hφy : φ y = 1 := by
    simp [φ, y]
  have hφc : φ c = 1 := by
    simp only [c, map_mul, map_inv, hφx, hφy, inv_one, mul_one, mul_inv_cancel]
  have hφw : φ w = Multiplicative.ofAdd (1 : ℤ) := by
    simp only [w, map_mul, map_pow, hφx, hφy, one_pow, mul_one]
  have hconj_eq : ∀ a b : FreeGroup (Fin 2), IsConj a b → φ a = φ b := by
    rintro a b ⟨u, hu⟩
    have h1 : φ (u : FreeGroup (Fin 2)) * φ a = φ b * φ (u : FreeGroup (Fin 2)) := by
      have h := congrArg φ hu.eq
      simpa only [map_mul] using h
    rw [mul_comm (φ b)] at h1
    exact mul_left_cancel h1
  have hconj_inv : ∀ a b : FreeGroup (Fin 2), IsConj a b⁻¹ → φ a = (φ b)⁻¹ :=
    fun a b h => (hconj_eq a b⁻¹ h).trans (map_inv φ b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hy : y ^ 2013 * y = y * y ^ 2013 := by
      rw [← pow_succ, ← pow_succ']
    have hcw : c = w * (y * w⁻¹ * y⁻¹) := by
      simp only [c, w, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (y ^ 2013) y, hy, mul_assoc y (y ^ 2013), ← mul_assoc (y ^ 2013),
        mul_inv_cancel, one_mul]
    have hmem_gen : ∀ u : FreeGroup (Fin 2),
        u * (y * u⁻¹ * y⁻¹) ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) := by
      intro u
      have hu : u ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) :=
        Subgroup.subset_normalClosure (Set.mem_singleton u)
      exact mul_mem hu (Subgroup.normalClosure_normal.conj_mem u⁻¹ (inv_mem hu) y)
    rw [hcw]
    exact hmem_gen w
  · intro hc
    let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
    have hψx : ψ x = Equiv.swap 0 1 := by
      simp [ψ, x]
    have hψy : ψ y = Equiv.swap 1 2 := by
      simp [ψ, y]
    have hψ := congrArg (fun g => ψ g (0 : Fin 3)) hc
    simp only [c, map_mul, map_inv, map_one, hψx, hψy,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_inv,
      Equiv.swap_apply_def] at hψ
    revert hψ
    decide
  · intro h
    have h1 : φ c = φ w := hconj_eq c w h
    have h1' : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
      hφc.symm.trans (h1.trans hφw)
    have h2 := congrArg Multiplicative.toAdd h1'
    simp only [toAdd_one, toAdd_ofAdd] at h2
    norm_num at h2
  · intro h
    have h1 : φ c = (φ w)⁻¹ := hconj_inv c w h
    have h1' : (1 : Multiplicative ℤ) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ :=
      hφc.symm.trans (h1.trans (congrArg Inv.inv hφw))
    have h2 := congrArg Multiplicative.toAdd h1'
    simp only [toAdd_one, toAdd_inv, toAdd_ofAdd] at h2
    norm_num at h2
