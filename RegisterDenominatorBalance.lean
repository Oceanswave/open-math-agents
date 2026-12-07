import SiblingMediantBound
namespace MinkowskiSeparation.Bisection

def area (s:Registers):ℤ:=s.1*s.2.1-s.1*s.2.2.2-s.2.1*s.2.2.1
theorem area_next (s:Registers):area (next s)=2*area s:=by
  rcases s with ⟨b,d,l,h⟩
  unfold next;split <;> dsimp [area,left,right,midpoint] <;> ring
theorem area_along_path (n:ℕ):area (registers n)=(2:ℤ)^(16+n):=by
  induction n with
  | zero=>decide
  | succ n ih=>change area (next (registers n))=_;rw [area_next,ih,←Nat.add_assoc,pow_succ];ring

theorem den_positive (n:ℕ):0 < (registers n).1 ∧ 0 < (registers n).2.1:=by
  induction n with
  | zero=>decide
  | succ n ih=>
    change 0 < (next (registers n)).1 ∧ 0 < (next (registers n)).2.1
    unfold next
    split <;> dsimp only [left,right] <;> omega

def weightU (s:Registers):ℤ:=s.2.1-2*s.2.2.2
def weightV (s:Registers):ℤ:=s.1-2*s.2.2.1
def margin (s:Registers):ℤ:=min (weightV s) (weightU s)

theorem weights_exact (n:ℕ) : let s:=registers n
    s.1*weightU s+s.2.1*weightV s=(2:ℤ)^(17+n):=by
  let s:=registers n
  have ar:=area_along_path n
  change area s=_ at ar
  change s.1*weightU s+s.2.1*weightV s=_
  rw [show 17+n=(16+n)+1 by omega,pow_succ,←ar]
  dsimp only [area,weightU,weightV];ring

theorem mediant_bound (n k:ℕ) (keep:persistent (other (registers n)))
    (thin:(2:ℤ)^k*margin (registers n) < min (registers n).1 (registers n).2.1):
    (k:ℤ)*((registers n).1+(registers n).2.1)*|midpoint (registers n)| ≤ (2:ℤ)^(17+n):=by
  let s:=registers n
  obtain ⟨bp,dp⟩:=den_positive n
  have gap:=sibling_gap s k bp.le dp.le keep thin
  have minB:margin s ≤ weightU s:=min_le_right _ _
  have minD:margin s ≤ weightV s:=min_le_left _ _
  have bound:(k:ℤ)*|midpoint s| ≤ margin s:=gap
  have one:=mul_le_mul_of_nonneg_left (bound.trans minB) bp.le
  have two:=mul_le_mul_of_nonneg_left (bound.trans minD) dp.le
  have tot:s.1*weightU s+s.2.1*weightV s=(2:ℤ)^(17+n):=weights_exact n
  change (k:ℤ)*(s.1+s.2.1)*|midpoint s| ≤ _
  nlinarith only [one,two,tot]
#print axioms weights_exact
#print axioms mediant_bound
end MinkowskiSeparation.Bisection

