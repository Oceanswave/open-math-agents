import FixedReturnEigencones
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion

private theorem constant_profile {s:ℕ→Bool} {z d:ℕ} {v:Bool} (same:∀i<d,s (z+i)=v):
    subcounts (zeroPrefix s) z d=if v then 0 else (d:ℤ):=by
  induction d with
  | zero=>simp [subcounts]
  | succ d ih=>
    have diff:=zero_delta s z d
    rw [same d (by omega),ih (fun i hi=>same i (by omega))] at diff
    cases v <;> simp_all only [Bool.false_eq_true,if_false,if_true,Nat.cast_succ] <;> omega

theorem balanced_six_mixed {s:ℕ→Bool} {α:ℝ} {L:ℕ} (small:6<L)
    (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix s) L) (z:ℕ):
    ∀v:Bool,∃i:Fin 6,s (z+i.val)=v:=by
  intro v
  have cnt:=legal z 6 (by decide) small
  norm_num only [Nat.cast_ofNat] at cnt
  have low:(1:ℤ)≤⌊6*α⌋:=Int.le_floor.mpr (by simpa using lo)
  have high:⌈6*α⌉≤(5:ℤ):=Int.ceil_le.mpr (by simpa using hi)
  by_contra! missing
  have same:∀i<6,s (z+i)=!v:=by
    intro i fit
    have h:=missing (⟨i,fit⟩:Fin 6)
    cases v <;> cases q:s (z+i) <;>simp_all
  have eq:=constant_profile same
  cases v <;> simp at eq <;>omega

theorem six_floor {s:ℕ→Bool} (z:ℕ) (mixed:∀v:Bool,∃i:Fin 6,s (z+i.val)=v):
    Floor 1 (digitsMatrix s z 6):=by
  let w:=List.ofFn (fun i:Fin 6=>s (z+i.val))
  have read_:reads s z w:=by intro i fit;simp only [w,List.getElem_ofFn]
  have mat:digitsMatrix s z 6=matrixWord w:=by simpa [w] using reads_matrix read_
  have eq:w=[s z,s (z+1),s (z+2),s (z+3),s (z+4),s (z+5)]:=by
    simp [w,List.ofFn_succ]
  have member (v:Bool):v∈w:=by obtain ⟨i,e⟩:=mixed v;exact List.mem_ofFn.mpr ⟨i,e⟩
  rw [mat,eq]
  exact mixed_six _ _ _ _ _ _ (eq ▸ member true) (eq ▸ member false)

theorem floor_long_tail {s:ℕ→Bool} (six:∀z,Floor 1 (digitsMatrix s z 6)) (z d j:ℕ)
    (len:6*(j+1)≤d):Floor (2^j) (digitsMatrix s z d):=by
  have packed (j:ℕ):Floor (2^j) (digitsMatrix s z (6*(j+1))):=by
    induction j with
    | zero=>simpa using six z
    | succ j ih=>
      rw [show 6*(j+1+1)=6*(j+1)+6 by omega,digits_join]
      have mul:=floor_merge ih (six (z+6*(j+1)))
      simpa [pow_succ,Nat.mul_comm] using mul
  let q:=6*(j+1)
  have pd:=packed j
  have eq:q+(d-q)=d:=Nat.add_sub_of_le len
  have de:=digit_diagonals s (z+q) (d-q)
  let A:=digitsMatrix s z q
  let B:=digitsMatrix s (z+q) (d-q)
  change Floor (2^j) A at pd
  have diag:0<B.a ∧ 0<B.d:=⟨de.1,de.2.1⟩
  rw [←eq,digits_join]
  change Floor (2^j) (A.merge B)
  obtain ⟨a,b,c,e⟩:=pd
  refine ⟨a.trans ((Nat.le_mul_of_pos_right _ diag.1).trans (Nat.le_add_right _ _)),
    b.trans ((Nat.le_mul_of_pos_right _ diag.1).trans (Nat.le_add_right _ _)),
    c.trans ((Nat.le_mul_of_pos_right _ diag.2).trans (Nat.le_add_left _ _)),
    e.trans ((Nat.le_mul_of_pos_right _ diag.2).trans (Nat.le_add_left _ _))⟩

theorem balanced_context_floor {s:ℕ→Bool} {α:ℝ} {L:ℕ} (small:6<L)
    (lo:1≤6*α) (hi:6*α≤5) (legal:shortCounts α (zeroPrefix s) L) (z d j:ℕ)
    (size:6*(j+1)≤d):Floor (2^j) (digitsMatrix s z d):=
  floor_long_tail (fun t=>six_floor t (balanced_six_mixed small lo hi legal t)) z d j size

#print axioms balanced_six_mixed
#print axioms balanced_context_floor
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

