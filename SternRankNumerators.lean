import NearRankDeterminant
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh

def diatomic : ℕ → ℕ
  | 0=>0
  | 1=>1
  | d+2=>if (d+2)%2=0 then diatomic ((d+2)/2) else diatomic ((d+2)/2)+diatomic ((d+2)/2+1)
termination_by d=>d
decreasing_by all_goals omega

theorem diatomic_even (d : ℕ) : diatomic (2*d)=diatomic d := by
  cases d with
  | zero=>decide +kernel
  | succ d=>
    rw [show 2*(d+1)=2*d+2 by omega,diatomic]
    simp only [show (2*d+2)%2=0 by omega,if_true,show (2*d+2)/2=d+1 by omega]

theorem diatomic_odd (d : ℕ) : diatomic (2*d+1)=diatomic d+diatomic (d+1) := by
  cases d with
  | zero=>decide +kernel
  | succ d=>
    rw [show 2*(d+1)+1=(2*d+1)+2 by omega,diatomic]
    simp only [show ¬((2*d+1+2)%2=0) by omega,if_false,show (2*d+1+2)/2=d+1 by omega]

theorem diatomic_positive (d : ℕ) (nz : 0<d) : 0<diatomic d := by
  induction d using Nat.strong_induction_on with
  | h d ih=>
    by_cases one:d=1
    · subst d;decide +kernel
    let t:=d/2
    have small:t<d:=by dsimp[t];omega
    have pos:0<t:=by dsimp[t];omega
    have ht:=ih t small pos
    rcases Nat.mod_two_eq_zero_or_one d with even|odd
    · rw [show d=2*t by dsimp[t];omega,diatomic_even];exact ht
    · rw [show d=2*t+1 by dsimp[t];omega,diatomic_odd];omega

theorem unit_odd (d : ℕ) (odd : d%2=1) : diatomic d=1 ↔ d=1 := by
  constructor
  · intro unit
    by_contra! other
    let t:=d/2
    have pos:0<t:=by dsimp[t];omega
    have p:=diatomic_positive t pos
    have q:=diatomic_positive (t+1) (by omega)
    rw [show d=2*t+1 by dsimp[t];omega,diatomic_odd] at unit
    omega
  · rintro rfl;decide +kernel

theorem coefficients_diatomic (k j : ℕ) (fit : j≤2^k) :
    coefficients k j=(diatomic (2^k-j),diatomic j) := by
  induction k generalizing j with
  | zero=>
    have h:j=0 ∨ j=1:=by simp only [pow_zero] at fit;omega
    rcases h with rfl|rfl <;> decide +kernel
  | succ k ih=>
    let t:=j/2
    have bound:t≤2^k:=by dsimp[t];rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have id:j=2*t:=by dsimp[t];omega
      rw [id,even_coeff,ih t bound,pow_succ,show 2^k*2-2*t=2*(2^k-t) by omega,diatomic_even,diatomic_even]
    · have id:j=2*t+1:=by dsimp[t];omega
      have next:t+1≤2^k:=by rw [pow_succ,id] at fit;omega
      have reflected:2^k*2-(2*t+1)=2*(2^k-(t+1))+1:=by omega
      have idx:2^k-(t+1)+1=2^k-t:=by omega
      rw [id,odd_coeff,ih t bound,ih (t+1) next,pow_succ,reflected,diatomic_odd,diatomic_odd,idx]
      dsimp only [add];congr 1;omega

theorem nearby_rank_diatomic (n j t P : ℕ) (jp : 0<j) (js : j<2^n)
    (lo : 2^t*j≤P+2^t) (hi : P≤2^t*j+2^t) :
    |det (vertex n j) (vertex (n+t) P)|=(diatomic ((P-2^t*j)+(2^t*j-P)):ℤ) := by
  by_cases right:2^t*j≤P
  · let D:=P-2^t*j
    have eq:2^t*j+D=P:=by dsimp[D];omega
    have sz:D≤2^t:=by dsimp[D];omega
    have along:=(basis_dets n j t D js sz).1
    rw [coefficients_diatomic t D sz,eq] at along
    rw [along,abs_of_nonneg (by positivity),Nat.sub_eq_zero_of_le right,Nat.add_zero]
  · let l:=j-1
    have edge:l+1=j:=by dsimp[l];omega
    have start:2^t*j=2^t*l+2^t:=by rw [←edge,Nat.mul_add,Nat.mul_one]
    let r:=P-2^t*l
    have eq:2^t*l+r=P:=by dsimp[r];omega
    have sz:r≤2^t:=by dsimp[r];omega
    have along:=(basis_dets n l t r (by omega) sz).2
    rw [coefficients_diatomic t r sz,edge,eq] at along
    rw [det_antisymm,abs_neg,along,abs_of_nonneg (by positivity)]
    have dist:(P-2^t*j)+(2^t*j-P)=2^t-r:=by omega
    rw [dist]

#print axioms coefficients_diatomic
#print axioms nearby_rank_diatomic
end MinkowskiSeparation.Stern

