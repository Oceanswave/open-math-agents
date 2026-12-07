import RelationalScore
import NativeScoreAlgebra
namespace CanonicalScoreAlgebra
private theorem state_eq {S:ℕ→State} (zero:S 0=(1237,697,607,302))
    (go:∀ n,S (n+1)=step (S n)):S=state:=by
  funext n;induction n with
  | zero=>exact zero
  | succ n ih=>rw [go,ih];rfl
private theorem block_eq {A:ℕ→ℕ→Mat} (id_:∀ n,A n 0=(1,0,0,1))
    (move_:∀ n t,let B:=A n t
      A n (t+1)=if test (state (n+t)) ≤ 0 then (B.1,B.2.1,B.1+B.2.2.1,B.2.1+B.2.2.2)
      else (B.1+B.2.2.1,B.2.1+B.2.2.2,B.2.2.1,B.2.2.2)):A=block:=by
  funext n t;induction t with
  | zero=>exact id_ n
  | succ t ih=>rw [move_,ih];rfl

private theorem score_eq {w:ℕ→ℕ} (id_:w 0=0)
    (go:∀ m,let B:=block (4096+6*m) 6
      w (m+1)=w m+Nat.log 2 ((4*B.2.1*B.2.2.1+1)^8)):w=score:=by
  funext m;induction m with
  | zero=>exact id_
  | succ m ih=>rw [go,ih];rfl

set_option maxRecDepth 100000 in
theorem blocks_check : OMA.R_oeis_a048820_R1_H3_R14_H1_R1.H3:=by
  intro S A w start update id_ move_ zero tick m r _
  have hs:S=state:=state_eq start update
  have ha:A=block:=block_eq id_ (by rw [←hs];exact move_)
  have hw:w=score:=score_eq zero (by rw [←ha];exact tick)
  have calc_:=all_blocks m r
  simp only [P] at calc_
  simpa only [hs,hw] using calc_
end CanonicalScoreAlgebra
#print axioms CanonicalScoreAlgebra.blocks_check
