import QuarterThetaPositivity
import WeightedGaussianDisks
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open HurwitzZeta Real Finset

def primaryPoint (v:ℤ×ℤ):GaussianInt := ⟨4*v.1+1,2*v.2⟩
def heatIndex (v:ℤ×ℤ):ℕ:=(primaryPoint v).norm.toNat
noncomputable def heatValue (t:ℝ):ℝ :=
  (4*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t/π))*evenKernel 0 (4*t/π)

theorem heat_pos {t:ℝ} (tp:0<t) : 0<heatValue t := by
  have e:=hasSum_int_evenKernel 0 (show 0<4*t/π by positivity)
  have E:0<evenKernel ((0:ℝ):UnitAddCircle) (4*t/π):=by
    rw [←e.tsum_eq]
    exact e.summable.tsum_pos (fun _=>(exp_pos _).le) 0 (exp_pos _)
  simpa [heatValue] using mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (PowerfulEuclid.Theta.quarter_theta_pos (t:=16*t/π) (by positivity))) E

theorem lattice_heat {t:ℝ} (tp:0<t) :
    HasSum (fun v:ℤ×ℤ=>((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ))) (heatValue t) := by
  let a:=fun i:ℤ=>4*((i:ℝ)+1/4)*exp (-π*((i:ℝ)+1/4)^2*(16*t/π))
  let b:=fun j:ℤ=>exp (-π*((j:ℝ)+0)^2*(4*t/π))
  have A:HasSum a (4*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t/π)):=by
    simpa [a,mul_assoc] using (hasSum_int_oddKernel (1/4) (show 0<16*t/π by positivity)).mul_left 4
  have B:HasSum b (evenKernel 0 (4*t/π)):=by
    simpa [b] using (hasSum_int_evenKernel 0 (show 0<4*t/π by positivity))
  have all:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have V:HasSum (fun v:ℤ×ℤ=>a v.1*b v.2) (heatValue t):=by
    rw [heatValue,←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact all.hasSum
  apply V.congr_fun
  intro ⟨i,j⟩
  have idx:((heatIndex (i,j):ℕ):ℤ)=(4*i+1)^2+(2*j)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  have eq:(heatIndex (i,j):ℝ)=(4*(i:ℝ)+1)^2+(2*(j:ℝ))^2:=by exact_mod_cast idx
  simp only [primaryPoint,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,eq,a,b,add_zero]
  rw [mul_assoc,←Real.exp_add,show 4*((i:ℝ)+1/4)=4*i+1 by ring]
  congr 2
  field_simp
  ring

private def fiberShell (n:ℕ) : {w:ℤ×ℤ // heatIndex w=n} ≃ {z:GaussianInt // z∈shell n} where
  toFun w:=⟨primaryPoint w.1,mem_shell.mpr ⟨by
    have H:=Int.toNat_of_nonneg (GaussianInt.norm_nonneg (primaryPoint w.1))
    change (heatIndex w.1:ℤ)=_ at H
    rw [w.property] at H;exact H.symm,by dsimp [normalized,primaryPoint];omega⟩⟩
  invFun z:=⟨((z.val.re-1)/4,z.val.im/2),by
    obtain ⟨E,L,R⟩:=mem_shell.mp z.property
    have P:primaryPoint ((z.val.re-1)/4,z.val.im/2)=z.val:=by
      apply Zsqrtd.ext <;> dsimp only [primaryPoint] <;> omega
    simp [heatIndex,P,E]⟩
  left_inv w:=by apply Subtype.ext;apply Prod.ext <;> dsimp only [primaryPoint] <;> omega
  right_inv z:=by
    obtain ⟨_,L,R⟩:=mem_shell.mp z.property
    apply Subtype.ext;apply Zsqrtd.ext <;> dsimp only [primaryPoint] <;> omega

theorem curve_heat {t:ℝ} (tp:0<t) :
    HasSum (fun n:ℕ=>((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n)) (heatValue t) := by
  classical
  apply ((lattice_heat tp).tsum_fiberwise heatIndex).congr_fun
  intro n
  let g:=fun z:{z:GaussianInt // z∈shell n}=>(z.val.re:ℝ)*exp (-t*n)
  have eq:(∑' w:{w:ℤ×ℤ // heatIndex w=n},((primaryPoint w.val).re:ℝ)*exp (-t*(heatIndex w.val:ℝ)))=
      ∑' z:{z:GaussianInt // z∈shell n},g z:=by
    rw [←(fiberShell n).tsum_eq g]
    apply tsum_congr
    intro w
    change _ = ((primaryPoint w.val).re:ℝ)*exp (-t*(n:ℝ))
    rw [w.property]
  change _ = ∑' w:{w:ℤ×ℤ // heatIndex w=n},((primaryPoint w.val).re:ℝ)*exp (-t*(heatIndex w.val:ℝ))
  rw [eq,tsum_fintype,real_coefficient,Int.cast_sum]
  simp [g,←sum_mul]
  exact (Finset.sum_attach _ _).symm

#print axioms curve_heat
#print axioms heat_pos
end PowerfulEuclid.CoefficientGrowth.GaussianShells
