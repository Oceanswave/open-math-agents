import EveryRunWord
import SmallDenRunFrequency
import CandidateShellEvidence
import CenteredItinerary
namespace MinkowskiSeparation.RunGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set
theorem exception_runs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q e:ℕ}
    (fit:p ≤ q) (height:2^e ≤ q) (upper:q < 2^(e+1)) (early:3150 ≤ e)
    (gap:|f ((p:ℝ)/q)-(p:ℝ)/q| < 1/(q:ℝ)^2) :
    let j:=2^(2*e)*p/q
    ∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=2*e ∧
      index bit rs ≤ j+1 ∧ j ≤ index bit rs+1 ∧ 2*e < 100*long rs:=by
  let n:=2*e
  let M:ℝ:=2^n
  let x:ℝ:=(p:ℝ)/q
  let j:=2^n*p/q
  have qp:0<q:=(show 0<2^e by positivity).trans_le height
  have pos:0<(q:ℝ):=by exact_mod_cast qp
  have mp:0<M:=by dsimp [M];positivity
  have inside:x∈Icc (0:ℝ) 1:=⟨by dsimp [x];positivity,(div_le_one pos).mpr (by exact_mod_cast fit)⟩
  have sc:M ≤ (q:ℝ)^2:=by
    dsimp [M,n];rw [Nat.mul_comm 2 e,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast height : (2:ℝ)^e ≤ q) 2
  have near:=gap.trans_le (one_div_le_one_div_of_le mp sc)
  have dl:=mul_lt_mul_of_pos_left (abs_lt.mp near).1 mp
  have du:=mul_lt_mul_of_pos_left (abs_lt.mp near).2 mp
  have unit:M*(1/M)=1:=by field_simp
  obtain ⟨i,hi,fa,fc,l,r⟩:=locate hf inside n
  change (i:ℝ) ≤ M*f x at l
  change M*f x ≤ (i:ℝ)+1 at r
  change M*(-(1/M)) < M*(f x-x) at dl
  change M*(f x-x) < M*(1/M) at du
  have low:(i:ℝ)<M*x+1:=by linarith only [l,du,unit]
  have high:M*x<(i:ℝ)+2:=by linarith only [r,dl,unit]
  have bp:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have a:=(div_le_iff₀ bp).mp fa
  have c:=(le_div_iff₀ dp).mp fc
  have an:(vertex n i).1*q ≤ (vertex n i).2*p:=by
    dsimp [x] at a;rw [div_mul_eq_mul_div] at a
    exact_mod_cast (by simpa only [mul_comm (p:ℝ)] using (le_div_iff₀ pos).mp a :
      ((vertex n i).1:ℝ)*q ≤ (vertex n i).2*p)
  have cn:p*(vertex n (i+1)).2 ≤ (vertex n (i+1)).1*q:=by
    dsimp [x] at c;rw [div_mul_eq_mul_div] at c
    exact_mod_cast (div_le_iff₀ pos).mp c
  have mn:min (mesh n i).b (mesh n i).d ≤ q:=Shadow.closed_den (oriented n i hi) qp an cn
  obtain ⟨bit,rs,positive,len,code⟩:=represent n i hi
  have dim:=minimum rs bit positive
  rw [len,code] at dim
  have mlow:(den rs).2^2 ≤ 4*2^rs.sum:=by
    rw [len,←dim]
    apply (Nat.pow_le_pow_left (mn.trans upper.le) 2).trans
    have eq:(2^e:ℕ)^2=2^n:=by rw [←pow_mul];congr 1;dsimp [n];omega
    rw [pow_succ 2 e,mul_pow,eq];omega
  have bound:=explicit_threshold positive (by omega : 6300 ≤ rs.sum) mlow
  have whereL:i*q < 2^n*p+q:=by
    have z:=mul_lt_mul_of_pos_right low pos
    dsimp [x] at z
    field_simp at z
    exact_mod_cast (by simpa [M,mul_comm,mul_assoc,mul_left_comm] using z :
      (i:ℝ)*q < 2^n*p+q)
  have whereR:2^n*p < (i+2)*q:=by
    dsimp [x] at high
    rw [←mul_div_assoc] at high
    change 2^n*(p:ℝ)/q < (i:ℝ)+2 at high
    exact_mod_cast (div_lt_iff₀ pos).mp high
  refine ⟨bit,rs,positive,len,?_,?_,by simpa only [len] using bound⟩
  · change index bit rs ≤ j+1
    rw [code]
    have b:2^n*p < q*(j+1):=Nat.lt_mul_div_succ _ qp
    by_contra! bad
    have z:=Nat.mul_le_mul_right q (show j+2 ≤ i by omega)
    nlinarith only [z,b,whereL]
  · change j ≤ index bit rs+1
    rw [code]
    have b:j < i+2:=(Nat.div_lt_iff_lt_mul qp).mpr whereR
    omega
#print axioms exception_runs
end MinkowskiSeparation.RunGrowth

