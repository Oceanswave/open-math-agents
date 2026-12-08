import MaximalRunCriterion
namespace MinkowskiSeparation.Bisection.Fourfold

def frame (side:Bool) (s:Registers):Registers:=
  if side then s else (s.2.1,s.1,s.2.2.2,s.2.2.1)

def traverse (v:Registers) (t:ℕ):Registers:=
  let b:=v.1
  let d:=v.2.1
  let l:=v.2.2.1
  let h:=v.2.2.2
  (b,d+(t:ℤ)*b,(2:ℤ)^t*l,d+(t:ℤ)*b-(2:ℤ)^t*(d-h+(t:ℤ)*l))

theorem traverse_zero (v:Registers):traverse v 0=v:=by
  rcases v with ⟨b,d,l,h⟩
  simp [traverse]

theorem traverse_succ (v:Registers) (t:ℕ):traverse v (t+1)=left (traverse v t):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [traverse,left,midpoint,Nat.cast_add,Nat.cast_one,pow_succ,Prod.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring⟩

theorem path_direction (n:ℕ):goesLeft n=decide (midpoint (registers n) ≤ 0):=by
  rw [←encode_path];simp only [goesLeft,signed_decision]

theorem midpoint_ne (n:ℕ):midpoint (registers n)≠0:=by
  intro equal
  have pos:0 < (registers (n+1)).2.2.2:=(offset_bounds (n+1) false).1
  change 0 < (next (registers n)).2.2.2 at pos
  simp [next,equal,left] at pos

private theorem flip_right' (v:Registers):frame false (right v)=left (frame false v):=by
  rcases v with ⟨b,d,l,h⟩
  simp only [frame,Bool.false_eq_true,if_false,right,left,midpoint,Prod.mk.injEq]
  exact ⟨trivial,by ring,trivial,by ring⟩

theorem run_step (n:ℕ) (side:Bool) (same:goesLeft n=side):
    frame side (registers (n+1))=left (frame side (registers n)):=by
  rw [path_direction] at same
  change frame side (next (registers n))=_
  cases side
  · have no:¬midpoint (registers n)≤0:=by simpa using same
    rw [next,if_neg no,flip_right']
  · have yes:midpoint (registers n)≤0:=of_decide_eq_true same
    simp [frame,next,yes]

theorem direction_of_margin (n:ℕ) (side:Bool):
    goesLeft n=side ↔ 0<(left (frame side (registers n))).2.2.2:=by
  have neq:=midpoint_ne n
  rw [path_direction]
  cases side
  · have rev:midpoint (frame false (registers n))= -midpoint (registers n):=by
      simp [frame,midpoint];ring
    change decide (midpoint (registers n)≤0)=false ↔ 0 < -midpoint (frame false (registers n))
    rw [rev,neg_neg];simp
  · change decide (midpoint (registers n)≤0)=true ↔ 0 < -midpoint (registers n)
    rw [decide_eq_true_eq];omega

def runFor (n:ℕ) (side:Bool) (t:ℕ):Prop:=∀ j<t,goesLeft (n+j)=side

theorem traverse_path (n:ℕ) (side:Bool) (t:ℕ) (run:runFor n side t):
    frame side (registers (n+t))=traverse (frame side (registers n)) t:=by
  induction t with
  | zero=>rw [Nat.add_zero,traverse_zero]
  | succ t ih=>
    rw [←Nat.add_assoc,run_step _ _ (run t (by omega)),traverse_succ,ih (fun j h=>run j (by omega))]
    
theorem frame_pos (n:ℕ) (side:Bool):let v:=frame side (registers n)
    0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2.1 ∧ 0<v.2.2.2:=by
  have a:=(offset_bounds n true).1
  have b:=(offset_bounds n false).1
  obtain ⟨bp,dp⟩:=den_positive n
  cases side <;> simp only [frame,sidePair,Bool.false_eq_true,if_false,if_true] at * <;> tauto

private theorem previous_margin {v:Registers} (dp:0<v.2.1) (bp:0<v.1) (lp:0<v.2.2.1) (hp:0<v.2.2.2)
    {t:ℕ} (yes:0<(traverse v (t+1)).2.2.2):0<(traverse v t).2.2.2:=by
  cases t with
  | zero=>simpa only [traverse_zero] using hp
  | succ k=>
    let d:=v.2.1
    let b:=v.1
    let l:=v.2.2.1
    let h:=v.2.2.2
    let t:ℕ:=k+1
    have big:1≤(t:ℤ):=by dsimp only [t];omega
    have gain:b≤(t:ℤ)*b:=by simpa using mul_le_mul_of_nonneg_right big bp.le
    have monotone:0≤(2:ℤ)^t*l:=mul_nonneg (by positivity) lp.le
    change 0 < d+(↑(t+1):ℤ)*b-(2:ℤ)^(t+1)*(d-h+↑(t+1)*l) at yes
    change 0 < d+(t:ℤ)*b-(2:ℤ)^t*(d-h+(t:ℤ)*l)
    rw [Nat.cast_add,Nat.cast_one,pow_succ] at yes
    change 0<d at dp
    nlinarith only [yes,gain,monotone,dp]

theorem run_iff_margin (n:ℕ) (side:Bool) (t:ℕ):
    runFor n side t ↔ 0<(traverse (frame side (registers n)) t).2.2.2:=by
  obtain ⟨bp,dp,lp,hp⟩:=frame_pos n side
  constructor
  · intro run
    rw [←traverse_path _ _ _ run]
    exact (frame_pos (n+t) side).2.2.2
  · induction t with
    | zero=>intro _ j hj;omega
    | succ t ih=>
      intro pos
      have earlier:=ih (previous_margin dp bp lp hp pos)
      have dir:goesLeft (n+t)=side:=(direction_of_margin ..).mpr (by
        rw [traverse_path _ _ _ earlier,←traverse_succ];exact pos)
      intro j less
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp less) with lt|eq
      · exact earlier j lt
      · exact eq ▸ dir

#print axioms run_iff_margin
end MinkowskiSeparation.Bisection.Fourfold

