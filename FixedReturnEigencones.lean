import TiledReturnEigencones
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Christoffel MinkowskiSeparation.Jump MinkowskiSeparation.Swaps.Distortion
open Swap Set OMA.S_oeis_a048820

theorem digits_shift (s:ℕ→Bool) (T b d:ℕ):
    digitsMatrix (fun j=>s (T+j)) b d=digitsMatrix s (T+b) d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>rw [digitsMatrix,digitsMatrix,ih,Nat.add_assoc]

theorem actual_projects {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (b d:ℕ):
    projects (digitsMatrix (bit x) b d) (param (cellAt x b) x) (param (cellAt x (b+d)) x):=
  transport_chart hf unit fx nd b d

theorem fixed_return_interval {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (T B:ℕ) {α:ℝ} (v:FareyBracket α) (irr:Irrational α)
    (legal:shortCounts α (zeroPrefix (fun j=>bit x (T+j))) (v.m+v.n))
    (kp:0<v.a+v.b) (kl:v.a+v.b<(v.m+v.n:ℕ)) (mh:2≤v.m)
    (ut:4≤trace (matrixWord (word v.a v.m))) (dt:4≤trace (matrixWord (word v.b v.n))):
    let k:=v.a+v.b;let L:=v.m+v.n
    let U:=matrixWord (profileWord k L k v.m);let D:=matrixWord (profileWord k L (k-1) v.n)
    ∃(H:ℕ→ℤ) (b:ℕ) (u:LoopEigen U) (d:LoopEigen D),B≤b ∧ b<B+L ∧
      let A:=visits H k v.m v.n b
      (∀i,central k (H (A i))) ∧ StrictMono A ∧
      (∀i j,A i<j → j<A (i+1) → ¬central k (H j)) ∧
      (∀i,param (cellAt x (T+A i)) x∈Icc (min u.ray d.ray) (max u.ray d.ray)):=by
  intro k L U D
  obtain ⟨H,walk,upper,lower,trU,trD,_,_⟩:=legal_loop_matrices v irr legal kp kl mh
  have Udet:determinant U=1:=determinant_one _
  have Ddet:determinant D=1:=determinant_one _
  have u4:4≤trace U:=trU ▸ ut
  have d4:4≤trace D:=trD ▸ dt
  obtain ⟨u⟩:=loop_eigen_exists Udet u4
  obtain ⟨d⟩:=loop_eigen_exists Ddet d4
  have len:(L:ℤ)=(v.m:ℤ)+v.n:=by push_cast [L];rfl
  have det:k*(v.m:ℤ)+1=v.a*(L:ℤ):=by rw [len];dsimp[k];linear_combination -v.det
  obtain ⟨j,jl,hit⟩:=first_visit kp kl det walk B
  have fit:j<L:=by exact_mod_cast jl
  let b:=B+j
  let A:=visits H k v.m v.n b
  obtain ⟨all_,strict,first⟩:=visit_schedule kp kl v.mp v.np len det walk b hit
  refine ⟨H,b,u,d,by dsimp[b];omega,by dsimp[b];omega,all_,strict,first,?_⟩
  let z:=fun i=>param (cellAt x (T+A i)) x
  apply tiled_future_in_cone (positive_of_trace Udet (by omega)) (positive_of_trace Ddet (by omega)) Udet Ddet u d z
  · intro i;exact (tail_positive hf unit fx nd _).le
  · intro i
    have next:A (i+1)=A i+(if H (A i)=k then v.m else v.n):=rfl
    rcases all_ i with tag|tag
    · change H (A i)=k-1 at tag
      rw [if_neg (show H (A i)≠k by omega)] at next
      have mat:=lower (A i) tag
      rw [digits_shift] at mat
      change digitsMatrix (bit x) (T+A i) v.n=D at mat
      apply Or.inr
      dsimp only [z]
      rw [next,←Nat.add_assoc,←mat]
      exact actual_projects hf unit fx nd _ _
    · change H (A i)=k at tag
      rw [if_pos tag] at next
      have mat:=upper (A i) tag
      rw [digits_shift] at mat
      change digitsMatrix (bit x) (T+A i) v.m=U at mat
      apply Or.inl
      dsimp only [z]
      rw [next,←Nat.add_assoc,←mat]
      exact actual_projects hf unit fx nd _ _

#print axioms profile_to_rotate
#print axioms profile_full_trace
#print axioms loop_trace_identities
#print axioms legal_loop_matrices
#print axioms loop_eigen_exists
#print axioms tiled_future_in_cone
#print axioms fixed_return_interval
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

