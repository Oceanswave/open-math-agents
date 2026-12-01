import Mathlib

open NormedSpace
open scoped InnerProductSpace

namespace SphereExtension

abbrev Sphere (X : Type*) [Norm X] := {x : X // ‖x‖ = 1}

/-- Distance preservation on the full unit sphere already determines a unique
real linear isometric embedding between the ambient inner product spaces. -/
theorem unique_linear_extension {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] (f : Sphere X → Sphere Y) (iso : Isometry f) :
    ∃! L : X →ₗᵢ[ℝ] Y, ∀ u : Sphere X, L u.val = (f u).val := by
  classical
  let F (x : X) := if h : x=0 then (0:Y) else ‖x‖ • (f ⟨normalize x,norm_normalize h⟩).val
  have scale (u : Sphere X) {r : ℝ} (hr : 0<r) : F (r • u.val)=r • (f u).val := by
    have nr : ‖r • u.val‖=r := by simp [norm_smul,abs_of_pos hr,u.2]
    have nz : r • u.val≠0 := norm_ne_zero_iff.mp (nr.trans_ne hr.ne')
    have unit : (⟨normalize (r • u.val),norm_normalize nz⟩ : Sphere X)=u :=
      Subtype.ext ((normalize_smul_of_pos hr _).trans (normalize_eq_self_of_norm_eq_one u.2))
    simp only [F,dif_neg nz,unit,nr]
  have normF (x : X) : ‖F x‖=‖x‖ := by
    by_cases h : x=0 <;> simp [F,h,norm_smul,(f _).property]
  have innerF (x y : X) : ⟪F x,F y⟫_ℝ=⟪x,y⟫_ℝ := by
    by_cases hx : x=0
    · simp [hx,F]
    by_cases hy : y=0
    · simp [hy,F]
    let u : Sphere X := ⟨normalize x,norm_normalize hx⟩
    let v : Sphere X := ⟨normalize y,norm_normalize hy⟩
    have hd := iso.dist_eq u v
    simp only [Subtype.dist_eq,dist_eq_norm] at hd
    have h := congrArg (· ^ 2) hd
    rw [norm_sub_sq_real,norm_sub_sq_real,(f u).2,(f v).2,u.2,v.2] at h
    have gram : ⟪(f u).val,(f v).val⟫_ℝ=⟪u.val,v.val⟫_ℝ := by linarith
    simp only [F,dif_neg hx,dif_neg hy]
    change ⟪‖x‖ • (f u).val,‖y‖ • (f v).val⟫_ℝ=⟪x,y⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right,gram,← real_inner_smul_right,← real_inner_smul_left]
    simp [u,v]
  have addF (x y : X) : F (x+y) = F x + F y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,innerF]
    abel
  have smulF (r : ℝ) (x : X) : F (r • x) = r • F x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,innerF]
    ring
  let L : X →ₗᵢ[ℝ] Y := { toFun := F, map_add' := addF, map_smul' := smulF, norm_map' := normF }
  have agrees (u : Sphere X) : L u.val = (f u).val := by
    change F u.val = _
    simpa using scale u one_pos
  refine ⟨L,agrees,fun M hM => ?_⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  let u : Sphere X := ⟨normalize x,norm_normalize hx⟩
  have decomp : ‖x‖ • u.val = x := norm_smul_normalize x
  calc
    M x = M (‖x‖ • u.val) := congrArg M decomp.symm
    _ = ‖x‖ • (f u).val := by rw [map_smul,hM]
    _ = L (‖x‖ • u.val) := by rw [map_smul,agrees]
    _ = L x := congrArg L decomp

#print axioms unique_linear_extension
end SphereExtension
