import RelationalScore
import NativeScoreAlgebra
namespace CanonicalScoreAlgebra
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
#print axioms CanonicalScoreAlgebra.anchor_check
