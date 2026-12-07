import ExceptionalDimension
import SlowExceptional
namespace MinkowskiLocalSlopes.Mesh.Blocks
open Set OMA.S_oeis_a048820
noncomputable def inverseCurve (y : ℝ) := (12*y-4)/(1+5*y)

theorem inverse_on {z : ℝ} (mem : z∈Icc (24/55:ℝ) (7/16)) : inverseCurve (curve z)=z := by
  have pos : 0<12-5*z:=by linarith [mem.2]
  have numerator : 0<4+z:=by linarith [mem.1]
  have den : 0<1+5*((4+z)/(12-5*z)):=by positivity
  let y:=curve z
  have relation : y*(12-5*z)=4+z := div_mul_cancel₀ _ pos.ne'
  change (12*y-4)/(1+5*y)=z
  apply (div_eq_iff den.ne').mpr
  change 12*y-4=z*(1+5*y)
  linear_combination relation

theorem inverse_lipschitz : LipschitzOnWith 32 inverseCurve (Ici (0:ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  change 0≤a at ha
  change 0≤b at hb
  have dena : 0<1+5*a:=by positivity
  have denb : 0<1+5*b:=by positivity
  have diff : inverseCurve a-inverseCurve b=32*(a-b)/((1+5*a)*(1+5*b)) := by
    unfold inverseCurve
    field_simp
    <;> ring
  rw [Real.dist_eq,Real.dist_eq,diff,abs_div,abs_of_pos (mul_pos dena denb),abs_mul]
  norm_num
  apply (div_le_iff₀ (mul_pos dena denb)).mpr
  have lower : 1≤(1+5*a)*(1+5*b):=by nlinarith [mul_nonneg ha hb]
  have scale:=mul_le_mul_of_nonneg_left lower (by positivity : 0≤32*|a-b|)
  nlinarith only [scale,abs_nonneg (a-b)]

theorem slow_crossing_dimension {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    dimH {z ∈ Icc (24/55:ℝ) (7/16) | f z=curve z ∧ Slow f z} ≤ ENNReal.ofReal exponent := by
  let T:=exceptional∩Ici (0:ℝ)
  have subset_ : {z ∈ Icc (24/55:ℝ) (7/16) | f z=curve z ∧ Slow f z}⊆inverseCurve '' T := by
    rintro z ⟨mem,eq,slow⟩
    refine ⟨curve z,⟨slow_is_exceptional hf mem eq slow,?_⟩,inverse_on mem⟩
    change 0≤(4+z)/(12-5*z)
    exact div_nonneg (by linarith [mem.1]) (by linarith [mem.2])
  have lips : LipschitzOnWith 32 inverseCurve T:=inverse_lipschitz.mono Set.inter_subset_right
  exact (dimH_mono subset_).trans (lips.dimH_image_le.trans ((dimH_mono Set.inter_subset_left).trans exceptional_dimension))
#print axioms slow_crossing_dimension
end MinkowskiLocalSlopes.Mesh.Blocks

