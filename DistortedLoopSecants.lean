import ReferenceLoopGain
import EventualReturnOrdering
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion MinkowskiSeparation.ReturnGap Matrix Set
open scoped NNReal
noncomputable section

theorem box_return_gain (s:Box) (w:Word) {z:ℝ} (zp:0≤z):
    ((returnGain (boxRow s) (1,z.toNNReal) w:ℝ≥0):ℝ)=weight (w.act s) z/weight s z:=by
  simp [returnGain,MinkowskiSeparation.Swaps.Distortion.pair,boxRow,weight,Jump.Word.act,applyWord,Real.coe_toNNReal _ zp]
  ring

theorem distorted_loop_secant {U D:Word} {t L j:ℕ} (h:JointTrace U D t L)
    (size:L+2≤j) (ud:determinant U=1) (dd:determinant D=1)
    (u:LoopEigen U) (d:LoopEigen D) (v:LoopEigen (transposeLoop U)) (w:LoopEigen (transposeLoop D))
    {e:V} (head:0<e.1) (past:rowSlope e∈Icc (min v.ray w.ray) (max v.ray w.ray))
    {s:Box} (sb:0<s.b) (co:cone (distortion j) e (boxRow s))
    {z:ℝ} (future:z∈Icc (min u.ray d.ray) (max u.ray d.ray)):
    let g:=weight ((U.merge D).act s) z/weight s z
    (t^2<2^L ∧ g^2<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L<g^2):=by
  intro g
  let Vz:V:=(1,z.toNNReal)
  let M:=U.merge D
  have zp:0≤z:=(le_min u.pos.le d.pos.le).trans future.1
  have ep:0<MinkowskiSeparation.Swaps.Distortion.pair e Vz:=by
    simpa [MinkowskiSeparation.Swaps.Distortion.pair,Vz] using add_pos_of_pos_of_nonneg head (show 0≤e.2*z.toNNReal from zero_le)
  have sp:0<MinkowskiSeparation.Swaps.Distortion.pair (boxRow s) Vz:=by
    have bpos:0<(s.b:ℝ≥0):=by exact_mod_cast sb
    simpa [MinkowskiSeparation.Swaps.Distortion.pair,Vz,boxRow] using add_pos_of_pos_of_nonneg bpos (show 0≤(s.d:ℝ≥0)*z.toNNReal from zero_le)
  let G:ℝ:=returnGain e Vz M
  have ref:=reference_loop_sign h ud dd u d v w past future
  have match_:G=eval (wordMatrix M) (futureCol (rowSlope e)) (futureCol z)/(futureCol (rowSlope e) ⬝ᵥ futureCol z):=real_return_gain head _ zp
  change (t^2<2^L ∧ _^2+1<(2:ℝ)^L) ∨ (2^L+9≤t^2 ∧ (2:ℝ)^L+1<_^2) at ref
  rw [←match_] at ref
  have real_:((returnGain (boxRow s) Vz M:ℝ≥0):ℝ)=g:=box_return_gain s M zp
  have eq:((distortion j:ℝ≥0):ℝ)=1+1/(4:ℝ)^j:=by simp [distortion]
  obtain ⟨up,down⟩:=cone_return_gain co M ep sp
  have up' := NNReal.coe_le_coe.mpr up
  have down' := NNReal.coe_le_coe.mpr down
  rw [NNReal.coe_mul,eq,real_] at up' down'
  have ht:=distorted_gain_sign (NNReal.coe_nonneg (returnGain e Vz M)) (real_ ▸ NNReal.coe_nonneg _) L j size up' down'
  exact ref.imp (fun r=>⟨r.1,ht.1 r.2⟩) (fun r=>⟨r.1,ht.2 r.2⟩)

#print axioms distorted_loop_secant
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

