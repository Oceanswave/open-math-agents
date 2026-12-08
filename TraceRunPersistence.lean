import NonlastTraceStep
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def anchorLength (v:TraceBracket) (d:Bool):ℕ:=if d then v.m else v.n
def movingLength (v:TraceBracket) (d:Bool):ℕ:=if d then v.n else v.m
def anchorRate (v:TraceBracket) (d:Bool):ℝ:=if d then upperMagnitude v else lowerMagnitude v
def movingRate (v:TraceBracket) (d:Bool):ℝ:=if d then lowerMagnitude v else upperMagnitude v

theorem oriented_rates_positive (i:ℕ) (d:Bool):0<anchorRate (stage i) d ∧ 0 < movingRate (stage i) d:=by
  obtain ⟨a,b⟩:=selected_rate_signs i
  cases d <;> simp [anchorRate,movingRate,upperMagnitude,lowerMagnitude,a,b]

theorem dominant_selects (i:ℕ) (d:Bool) (large:2*anchorRate (stage i) d < movingRate (stage i) d):
    (stage i).contracting=d:=by
  let v:=stage i
  have r:=mediant_rate (stage_refines i)
  have h:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at h
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at r
  obtain ⟨c1,c2⟩:=correction_relative i
  have p:0<correction v:=(small_correction i).1
  have sign:=selected_rate_signs i
  change 0<rate v.a v.m ∧ rate v.b v.n<0 at sign
  change correction v < 3/4*rate v.a v.m at c1
  change correction v < 3/4*(-rate v.b v.n) at c2
  change v.contracting=d
  cases d <;> cases e:v.contracting <;> first | rfl | skip
  · change 2*(-rate v.b v.n)<rate v.a v.m at large
    rw [next,if_pos e] at h
    change _ ∧ rate v.numerator v.length<0 at h
    linarith only [large,h.2,r,p,sign.2]
  · change 2*rate v.a v.m< -rate v.b v.n at large
    rw [next,if_neg (by rw [e];decide)] at h
    change 0<rate v.numerator v.length ∧ _ at h
    linarith only [large,h.1,r,c1,sign.1]

theorem oriented_step (i:ℕ) (d:Bool) (side:(stage i).contracting=d):
    let v:=stage i
    anchorLength v.next d=anchorLength v d ∧ anchorRate v.next d=anchorRate v d ∧
    movingLength v.next d=movingLength v d+anchorLength v d ∧
    movingRate v d-2*anchorRate v d ≤ movingRate v.next d ∧ movingRate v.next d ≤ movingRate v d ∧
    newMagnitude v=movingRate v.next d:=by
  let v:=stage i
  have drift:=step_magnitude i
  have p:=selected_rate_signs (i+1)
  change 0<rate v.next.a v.next.m ∧ rate v.next.b v.next.n<0 at p
  have pos:= (oriented_rates_positive i d).1
  change (if v.contracting then _ else _) at drift
  change v.contracting=d at side
  dsimp only
  cases d
  · have no:¬v.contracting=true:=by rw [side];decide
    rw [if_neg no] at drift
    rw [next,if_neg no] at p
    change v.next.n=v.n ∧ lowerMagnitude v.next=lowerMagnitude v ∧
      v.next.m=v.m+v.n ∧ upperMagnitude v-2*lowerMagnitude v ≤ upperMagnitude v.next ∧
      upperMagnitude v.next ≤ upperMagnitude v ∧ newMagnitude v=upperMagnitude v.next
    refine ⟨by simp [next,no],drift.1,by simp [next,no,TraceBracket.length],?_,?_,?_⟩
    · change 0<lowerMagnitude v at pos;linarith only [drift.2.2,pos]
    · change 0<lowerMagnitude v at pos;linarith only [drift.2.1,pos]
    · simp only [newMagnitude,next,no,Bool.false_eq_true,if_false,upperMagnitude,abs_of_pos p.1]
  · rw [if_pos side] at drift
    rw [next,if_pos side] at p
    change v.next.m=v.m ∧ upperMagnitude v.next=upperMagnitude v ∧
      v.next.n=v.n+v.m ∧ lowerMagnitude v-2*upperMagnitude v ≤ lowerMagnitude v.next ∧
      lowerMagnitude v.next ≤ lowerMagnitude v ∧ newMagnitude v=lowerMagnitude v.next
    refine ⟨by simp [next,side],drift.1,by simp [next,side,TraceBracket.length,Nat.add_comm],?_,?_,?_⟩
    · change 0<upperMagnitude v at pos;linarith only [drift.2.2,pos]
    · change 0<upperMagnitude v at pos;linarith only [drift.2.1,pos]
    · simp only [newMagnitude,next,side,if_true,lowerMagnitude,abs_of_neg p.2]

theorem run_persistence (i r:ℕ) (d:Bool):
    let v:=stage i
    let p:=anchorRate v d
    let q:=movingRate v d
    2*((r:ℝ)+1)*p<q → ∀k ≤ r,
      let w:=stage (i+k)
      w.contracting=d ∧ anchorRate w d=p ∧ anchorLength w d=anchorLength v d ∧
      movingLength w d=movingLength v d+k*anchorLength v d ∧
      q-2*(k:ℝ)*p ≤ movingRate w d:=by
  intro v p q far k cap
  have pp:0<p:=(oriented_rates_positive i d).1
  induction k with
  | zero=>
    have rp:0 ≤ (r:ℝ)*p:=mul_nonneg (Nat.cast_nonneg _) pp.le
    exact ⟨dominant_selects i d (by change 2*p<q;linarith only [far,rp]),rfl,rfl,by simp [v],by simp [q,v]⟩
  | succ k ih=>
    obtain ⟨side,ap,al,ml,rate_⟩:=ih (by omega)
    let z:=stage (i+k)
    obtain ⟨cl,cr,move,change_,_,_⟩:=oriented_step (i+k) d side
    change anchorRate z d=p at ap
    have rate':q-2*((k+1:ℕ):ℝ)*p ≤ movingRate z.next d:=by
      change movingRate z d-2*anchorRate z d ≤ movingRate z.next d at change_
      change q-2*(k:ℝ)*p ≤ movingRate z d at rate_
      rw [ap] at change_;push_cast;nlinarith only [rate_,change_]
    have cr':anchorRate z.next d=p:=cr.trans ap
    have order:z.next.contracting=d:=by
      apply dominant_selects (i+(k+1)) d
      change 2*anchorRate z.next d < movingRate z.next d
      rw [cr']
      have fit:((k+1:ℕ):ℝ) ≤ r:=by exact_mod_cast cap
      nlinarith only [far,rate',mul_le_mul_of_nonneg_right fit pp.le]
    exact ⟨order,cr',cl.trans al,by change movingLength (stage (i+k)).next d=_;rw [move,ml,al,Nat.succ_mul];omega,rate'⟩

#print axioms dominant_selects
#print axioms oriented_step
#print axioms run_persistence
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

