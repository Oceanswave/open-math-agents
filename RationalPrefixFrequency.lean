import RationalLongRunTest
import BinaryNeighborRuns
namespace MinkowskiSeparation.RunGrowth
open OMA.S_oeis_a048820
/-- For an inverse-square exception, the actual first 2e binary digits of p/q
have the stated frequency bound, with the floor defining the prefix even at a dyadic. -/
theorem rational_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q e:ℕ}
    (fit:p<q) (height:2^e≤q) (upper:q<2^(e+1)) (early:3150≤e)
    (gap:|f ((p:ℝ)/q)-(p:ℝ)/q| < 1/(q:ℝ)^2) :
    ∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=2*e ∧
      index bit rs=2^(2*e)*p/q ∧ 2*e < 100*(long rs+5):=by
  let j:=2^(2*e)*p/q
  have qp:0<q:=by omega
  have hi:j < 2^(2*e):=(Nat.div_lt_iff_lt_mul qp).mpr (Nat.mul_lt_mul_of_pos_left fit (by positivity))
  obtain ⟨bit,rs,pos,len,low,high,freq⟩:=exception_runs hf fit.le height upper early gap
  change index bit rs≤j+1 at low
  change j ≤ index bit rs+1 at high
  by_cases eq:index bit rs=j
  · exact ⟨bit,rs,pos,len,eq,by omega⟩
  by_cases less:index bit rs < j
  · have step:index bit rs+1=j:=by omega
    have room:index bit rs+1<2^rs.sum:=by simpa only [step,len] using hi
    obtain ⟨b,ts,positive,length,inc,left,_⟩:=successor_runs pos room
    exact ⟨b,ts,positive,length.trans len,inc.trans step,by omega⟩
  · have gt:j < index bit rs:=lt_of_le_of_ne (Nat.le_of_not_gt less) (Ne.symm eq)
    have room:0 < index bit rs:=(Nat.zero_le j).trans_lt gt
    obtain ⟨b,ts,positive,length,dec,left,_⟩:=predecessor_runs pos room
    refine ⟨b,ts,positive,length.trans len,?_,by omega⟩
    change index b ts=j
    omega

theorem one_in_101 {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q e:ℕ}
    (fit:p<q) (height:2^e≤q) (upper:q<2^(e+1)) (early:25250≤e)
    (gap:|f ((p:ℝ)/q)-(p:ℝ)/q| < 1/(q:ℝ)^2) :
    ∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=2*e ∧
      index bit rs=2^(2*e)*p/q ∧ 2*e < 101*long rs:=by
  obtain ⟨b,rs,pos,len,code,count⟩:=rational_prefix hf fit height upper (by omega) gap
  exact ⟨b,rs,pos,len,code,by omega⟩
#print axioms rational_prefix
#print axioms one_in_101
end MinkowskiSeparation.RunGrowth

