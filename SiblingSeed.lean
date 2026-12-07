import SiblingReduction
import SiblingExtinction
namespace MinkowskiSeparation.Bisection
def checkInitial : ℕ→Registers→Bool
  | 0,_=>true
  | n+1,v=>extinct 1 (other v) && checkInitial n (next v)
private theorem advance_good (n:ℕ) (v:Registers) (h:checkInitial n v=true) (i:ℕ) (early:i<n) :
    extinct 1 (other ((next^[i]) v))=true:=by
  induction n generalizing i v with
  | zero=>omega
  | succ n ih=>
    obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp h
    cases i with
    | zero=>exact first
    | succ i=>rw [Function.iterate_succ_apply];exact ih _ rest i (by omega)

private theorem iterate_registers (n:ℕ):registers n=(next^[n]) start:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change next (registers n)=_;rw [ih,Function.iterate_succ_apply']

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem initial : checkInitial 4096 start=true:=by decide +kernel

theorem seed_extinctions : OMA.R_oeis_a048820_R1_H3_R13.H2:=by
  change ∀ n:ℕ,n<4096 → extinct 1 (other (registers n))=true
  intro n early
  rw [iterate_registers];exact advance_good _ _ initial n early
end MinkowskiSeparation.Bisection
#print axioms MinkowskiSeparation.Bisection.seed_extinctions
