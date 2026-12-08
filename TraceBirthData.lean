import TraceRunPersistence
import CutoffScaleEstimates
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

theorem oriented_length (v:TraceBracket) (d:Bool):v.length=anchorLength v d+movingLength v d:=by
  cases d <;> simp [anchorLength,movingLength,TraceBracket.length,Nat.add_comm]

theorem oriented_determinant (v:TraceBracket) (d:Bool):
    logDet v=(anchorLength v d:ℝ)*movingRate v d+(movingLength v d:ℝ)*anchorRate v d:=by
  cases d <;> dsimp [anchorLength,movingLength,anchorRate,movingRate,upperMagnitude,lowerMagnitude,logDet] <;> ring

theorem birth_coordinates (i:ℕ):
    let v:=stage i
    let d:=!v.contracting
    anchorLength v.next d=v.length ∧ movingLength v.next d ≤ v.length ∧ anchorRate v.next d=newMagnitude v:=by
  let v:=stage i
  have s:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at s
  change anchorLength v.next (!v.contracting)=v.length ∧ movingLength v.next (!v.contracting) ≤ v.length ∧ anchorRate v.next (!v.contracting)=newMagnitude v
  cases e:v.contracting
  · rw [next,if_neg (by rw [e];decide)] at s
    simp [e,next,anchorLength,movingLength,anchorRate,newMagnitude,upperMagnitude,TraceBracket.length]
    exact (abs_of_pos s.1).symm
  · rw [next,if_pos e] at s
    simp [e,next,anchorLength,movingLength,anchorRate,newMagnitude,lowerMagnitude,TraceBracket.length]
    exact (abs_of_neg s.2).symm

theorem large_birth_run (i:ℕ):
    let v:=stage i
    let b:=v.length
    let d:=!v.contracting
    let r:=b^67
    100 ≤ b → newMagnitude v < 1/(b:ℝ)^70 →
    ∀k ≤ r+1,
      let z:=stage ((i+1)+k)
      z.contracting=d ∧ anchorLength z d=b ∧
      movingLength z d=movingLength v.next d+k*b ∧
      1/(10*(b:ℝ)) < movingRate z d:=by
  intro v b d r big tiny
  let w:=v.next
  let a:=movingLength w d
  let p:=anchorRate w d
  let q:=movingRate w d
  obtain ⟨born,short,eq⟩:=birth_coordinates i
  change anchorLength w d=b at born
  change a ≤ b at short
  change p=newMagnitude v at eq
  have pp:0<p:=(oriented_rates_positive (i+1) d).1
  have det:1/5 < (b:ℝ)*q+(a:ℝ)*p:=by
    have h:1/5 < logDet w:=(determinant_bounds (i+1)).1
    rwa [oriented_determinant w d,born] at h
  have margin:=long_birth_margin big short pp (eq.symm ▸ tiny) det
  have br:0<(b:ℝ):=by exact_mod_cast (by omega : 0<b)
  have pos:0<1/(10*(b:ℝ)):=by positivity
  have cast_:((r:ℕ):ℝ)=(b:ℝ)^67:=by simp [r]
  have far:2*(((r+1:ℕ):ℝ)+1)*p < q:=by
    rw [Nat.cast_add_one,cast_];nlinarith only [margin,pos,pp]
  intro k cap
  obtain ⟨side,_,al,ml,lower⟩:=run_persistence (i+1) (r+1) d far k cap
  change anchorLength (stage ((i+1)+k)) d=anchorLength w d at al
  change movingLength (stage ((i+1)+k)) d=a+k*anchorLength w d at ml
  change q-2*(k:ℝ)*p ≤ movingRate (stage ((i+1)+k)) d at lower
  have kr:(k:ℝ) ≤ (b:ℝ)^67+1:=by rw [←cast_,←Nat.cast_add_one];exact_mod_cast cap
  exact ⟨side,al.trans born,born ▸ ml,by nlinarith only [margin,lower,mul_le_mul_of_nonneg_right kr pp.le,pp]⟩

#print axioms birth_coordinates
#print axioms large_birth_run
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

