import ForbiddenContactTrace
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiSeparation.MixedGrowth.Chords.Swap MinkowskiLocalSlopes.Mesh
open MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open OMA.S_oeis_a048820 Set
open scoped NNReal
noncomputable section

def behind (w:Word) (u:V):Prop:=∃ v:V,∃ t:ℝ≥0,0<v.1 ∧ 0<t ∧ applyWord w v=scaled t u

theorem scaled_inverse (s:ℝ≥0) (sp:0<s) (e:V):scaled s⁻¹ (scaled s e)=e:=by
  apply Prod.ext <;> dsimp [scaled] <;> rw [←mul_assoc,inv_mul_cancel₀ sp.ne',one_mul]

theorem behind_cone {w:Word} {u e:V} (low:Floor 1 w) (det:determinant w=1)
    (U:behind w u) (E:behind w e):cone (coneWidth w) e u:=by
  obtain ⟨v,t,vp,tp,eq⟩:=U
  obtain ⟨k,s,kp,sp,eq'⟩:=E
  have co:=common_prefix_exact low det vp kp
  rw [eq,eq'] at co
  have final:=scaled_cone co (inv_pos.mpr sp) (inv_pos.mpr tp)
  rwa [scaled_inverse s sp,scaled_inverse t tp] at final

theorem behind_eigen {W C D:Word} {e:V} {lam:ℝ≥0} (mat:W=C.merge D) (dp:0<D.a) (ep:0<e.1) (lp:0<lam)
    (eig:applyWord W e=scaled lam e):behind C e:=by
  refine ⟨applyWord D e,lam,add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast dp : 0<(D.a:ℝ≥0)) ep) zero_le,lp,?_⟩
  simpa [mat,apply_merge] using eig

def tailVec (x:ℝ) (n:ℕ):V:=(1,(param (cellAt x n) x).toNNReal)

theorem tail_positive {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):0<param (cellAt x n) x:=by
  have I:=fixed_interior hf un fx nd n
  exact (param_at_point (s:=cellAt x n) (positive n _) (positive n (address x n+1)) I.2.1 I.2.2).1

theorem behind_future {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (un:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ):
    behind (digitsMatrix (bit x) n k) (tailVec x n):=by
  let w:=digitsMatrix (bit x) n k
  let e:=tailVec x (n+k)
  let a:ℝ≥0:=w.a+w.c*e.2
  have ap:0<(w.a:ℝ≥0):=by exact_mod_cast (matrix_scale (bit x) n k).1
  have uy:(e.2:ℝ)=param (cellAt x (n+k)) x:=Real.coe_toNNReal _ (tail_positive hf un fx nd _).le
  have z:(↑(tailVec x n).2:ℝ)=param (cellAt x n) x:=Real.coe_toNNReal _ (tail_positive hf un fx nd _).le
  refine ⟨e,a,zero_lt_one,add_pos_of_pos_of_nonneg ap zero_le,?_⟩
  apply Prod.ext
  · change (w.a:ℝ≥0)*1+w.c*e.2=a*1;simp [a]
  · apply NNReal.eq
    have h:=transport_chart hf un fx nd n k
    change ((w.a:ℝ)+w.c*param (cellAt x (n+k)) x)*param (cellAt x n) x=
      (w.b:ℝ)+w.d*param (cellAt x (n+k)) x at h
    change (w.b:ℝ)*1+w.d*(e.2:ℝ)=((w.a:ℝ)+w.c*(e.2:ℝ))*((tailVec x n).2:ℝ)
    rw [mul_one,uy,z];exact h.symm

theorem behind_past {x:ℝ} (xp:0≤x) (n:ℕ) (w:List Bool)
    (matched:digitsMatrix (bit x) n w.length=matrixWord w.reverse):
    behind (matrixWord w) (boxRow (cellAt x (n+w.length))).swap:=by
  let l:=boxRow (cellAt x n)
  have eq:rowWord l (matrixWord w.reverse)=boxRow (cellAt x (n+w.length)):=by
    rw [←matched,←boxrow_act]
    exact congrArg boxRow (matrix_fits xp n w.length)
  have pos:0<l.swap.1:=by change 0<((cellAt x n).d:ℝ≥0);exact_mod_cast positive n (address x n+1)
  refine ⟨l.swap,1,pos,zero_lt_one,?_⟩
  have m:=reversed_row w l.swap
  rw [Prod.swap_swap,eq] at m
  have z:=congrArg Prod.swap m
  simpa [scaled,Prod.swap] using z.symm

#print axioms behind_cone
#print axioms behind_future
#print axioms behind_past
end
end MinkowskiSeparation.Swaps.Distortion

