import SupportedRationalCycles
import VertexLeftSecant
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem projective_expands {u x : ℝ} (u0 : 0 ≤ u) (ux : u ≤ x) (x1 : x < 1) :
    x-u ≤ projective x-projective u := by
  have xu:0 < 1-x:=sub_pos.mpr x1
  have uu:0 < 1-u:=sub_pos.mpr (ux.trans_lt x1)
  have eq:projective x-projective u=(x-u)/((1-x)*(1-u)):=by unfold projective;field_simp;ring
  have small:(1-x)*(1-u) ≤ 1:=by
    apply (mul_le_mul_of_nonneg_right (by linarith only [u0,ux] : 1-x ≤ 1) uu.le).trans
    linarith only [u0]
  rw [eq]
  apply (le_div_iff₀ (mul_pos xu uu)).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ux)

theorem nondyadic_at_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) : Nondyadic (ordinate f z) := by
  intro n j value
  let x:=rayUnit z
  have dom:=rayUnit_mem zp.le
  have unit:x∈Icc (0:ℝ) 1:=⟨dom.1,dom.2.le⟩
  have exact_ : x=point n j:=Orbit.dyadic_fiber hf unit n j value
  have yu:=Orbit.increasing hf unit (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) unit.2
  rw [hf.2.2.1] at yu
  change ordinate f z ≤ 1 at yu
  rw [value] at yu
  have bound:j ≤ 2^n:=by exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^n)).mp yu
  have pos:0 < j:=by
    by_contra! zero
    have j0:j=0:=by omega
    rw [j0] at value
    have xzero : f x=0:=by change f (z/(1+z))=0;simpa [ordinate] using value
    have back:=Orbit.dyadic_fiber hf unit 0 0 (by simpa using xzero)
    have x0:0 < x:=div_pos zp (by linarith only [zp])
    norm_num [point,vertex] at back
    linarith only [x0,back]
  let i:=j-1
  have id:i+1=j:=by dsimp[i];omega
  obtain ⟨u,u0,ux,_,gain⟩:=vertex_left_secant hf (n:=n) (i:=i) (id ▸ bound) pp (by norm_num : (0:ℝ) < 1)
  rw [id,←exact_] at ux gain
  have u1:u < 1:=ux.trans dom.2
  have r0:0 ≤ projective u:=div_nonneg u0 (sub_pos.mpr u1).le
  have upper:=line (projective u) r0
  change f (rayUnit (projective u))-f x ≤ P*(projective u-z) at upper
  rw [Rotation.rayUnit_projective u0 u1] at upper
  have exp:=projective_expands u0 ux.le dom.2
  have back:projective x=z:=projective_rayUnit zp.le
  rw [back] at exp
  linarith only [gain,upper,mul_le_mul_of_nonneg_left exp pp.le]

theorem irrational_at_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) : Irrational (ordinate f z) :=
  irrational_nondyadic_support hf zp pp line (nondyadic_at_support hf zp pp line)

#print axioms nondyadic_at_support
#print axioms irrational_at_support
end MinkowskiSeparation.MixedGrowth.Chords

