import OMAReductions.R_mo_112469_R1
import Mathlib

open OMA.S_mo_112469 Set

private theorem coord {m : ℕ} [NeZero m] (i : Fin m) (k : ℤ) :
    Int.divModEquiv m ((i.val : ℤ)+k*m) = (k,i) := by
  rw [add_comm]
  exact (Int.divModEquiv m).apply_symm_apply (k,i)

private theorem decompose {m : ℕ} [NeZero m] (x : ℤ) :
    ∃ (i : Fin m) (k : ℤ), (i.val : ℤ)+k*m = x := by
  obtain ⟨⟨k,i⟩,hx⟩ := (Int.divModEquiv m).symm.surjective x
  exact ⟨i,k,by simpa only [Int.divModEquiv_symm_apply, add_comm] using hx⟩

private def permuteLabels {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m)) : Equiv.Perm ℤ :=
  (Int.divModEquiv m).trans (((Equiv.refl ℤ).prodCongr σ).trans (Int.divModEquiv m).symm)

private theorem permute_act {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (i : Fin m) (k : ℤ) : permuteLabels σ ((i.val : ℤ)+k*m) = ((σ i).val : ℤ)+k*m := by
  change (Int.divModEquiv m).symm (((Equiv.refl ℤ).prodCongr σ) (Int.divModEquiv m _)) = _
  rw [coord]
  change k*m + ((σ i).val : ℤ) = _
  ring

private theorem class_swap {m : ℕ} [NeZero m] (i j : Fin m) (hne : i ≠ j) :
    IsClassTransposition (permuteLabels (Equiv.swap i j)) := by
  refine ⟨i.val,j.val,m,m,Int.natCast_nonneg _,Int.ofNat_lt.mpr i.isLt,
    Int.natCast_nonneg _,Int.ofNat_lt.mpr j.isLt,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨k,hk⟩ ⟨l,hl⟩
    have pair := congrArg (Int.divModEquiv m) (hk.trans hl.symm)
    change Int.divModEquiv m ((i.val : ℤ)+k*m) = Int.divModEquiv m ((j.val : ℤ)+l*m) at pair
    rw [coord,coord] at pair
    exact hne (congrArg Prod.snd pair)
  · intro k
    simp [permute_act]
  · intro x hi hj
    obtain ⟨u,k,rfl⟩ := decompose (m := m) x
    have ui : u ≠ i := by rintro rfl; exact hi ⟨k,rfl⟩
    have uj : u ≠ j := by rintro rfl; exact hj ⟨k,rfl⟩
    rw [permute_act, Equiv.swap_apply_of_ne_of_ne ui uj]

theorem OMA.solution : OMA.R_mo_112469_R1.H1 := by
  intro m hm σ
  let : NeZero m := ⟨hm.ne'⟩
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, classTranspositionGroup.one_mem, fun _ _ => rfl⟩
  | swap_mul σ i j ne ih =>
    obtain ⟨p,hp,act⟩ := ih
    let s := permuteLabels (Equiv.swap i j)
    have hs : s ∈ classTranspositionGroup := Subgroup.subset_closure (class_swap i j ne)
    refine ⟨s*p,classTranspositionGroup.mul_mem hs hp,?_⟩
    intro u k
    rw [Equiv.Perm.mul_apply,act]
    exact permute_act (Equiv.swap i j) (σ u) k
