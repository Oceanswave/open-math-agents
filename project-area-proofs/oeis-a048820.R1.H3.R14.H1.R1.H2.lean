import OMAReductions.R_oeis_a048820_R1_H3_R14_H1_R1
/-! Exact signed-state calculations and unimodular matrix bounds. Credit: @Oceanswave. -/
namespace CanonicalScoreAlgebra

abbrev State:=ℤ×ℤ×ℤ×ℤ
def test (v:State):ℤ:=2*v.2.2.1-2*v.2.2.2+v.2.1-v.1
def step (v:State):State:=if test v ≤ 0 then (v.1,v.1+v.2.1,2*v.2.2.1,-test v)
  else (v.1+v.2.1,v.2.1,test v,2*v.2.2.2)
def state:ℕ→State:=Nat.rec (1237,697,607,302) (fun _ v=>step v)
private theorem state_eq {S:ℕ→State} (zero:S 0=(1237,697,607,302))
    (go:∀ n,S (n+1)=step (S n)):S=state:=by
  funext n;induction n with
  | zero=>exact zero
  | succ n ih=>rw [go,ih];rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem anchor_check : OMA.R_oeis_a048820_R1_H3_R14_H1_R1.H2:=by
  intro S zero go
  have h:=state_eq zero go
  rw [h]
  decide +kernel
end CanonicalScoreAlgebra
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R14_H1_R1.H2:=CanonicalScoreAlgebra.anchor_check
