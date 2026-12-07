import CandidateShellReduction
import FiniteIntegerSeparation
import RationalShadow
namespace MinkowskiSeparation.ShellSearch
open Set MinkowskiConstruction MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Orbit MinkowskiSeparation.Strong

private theorem dist_of_integer {v s p q:ℕ} (qp:0<q)
    (lo:q*(v*q)<2^s+q*(p*2^s)) (hi:q*(p*2^s)<2^s+q*(v*q)) :
    |(v:ℝ)/2^s-(p:ℝ)/q|≤1/(q:ℝ)^2:=by
  have pos:0<(q:ℝ):=by exact_mod_cast qp
  have powpos:0<(2:ℝ)^s:=by positivity
  have l:(q:ℝ)*(v*q)<2^s+q*(p*2^s):=by exact_mod_cast lo
  have r:(q:ℝ)*(p*2^s)<2^s+q*(v*q):=by exact_mod_cast hi
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith only [r]
  · field_simp
    nlinarith only [l]

theorem shell_witness : OMA.R_oeis_a048820_R1_H3_R11_H1_R1.H2:=by
  refine ⟨vertex,⟨fun i=>rfl,even_vertex,odd_vertex⟩,?_⟩
  intro Q laws p q e left right height bad
  let n:=2*e
  let M:ℝ:=2^n
  let x:ℝ:=(p:ℝ)/q
  have qp:0<q:=by omega
  have pq:p≤q:=by omega
  have pos:0<(q:ℝ):=by exact_mod_cast qp
  have mp:0<M:=by dsimp [M];positivity
  have inside:x∈Icc (0:ℝ) 1:=⟨by dsimp [x];positivity,(div_le_one pos).mpr (by exact_mod_cast pq)⟩
  have val:minkowski x=dyad (Q p q):=by
    rw [unique_recursion laws];exact question_eq exists_question _ _ qp pq
  have gap:|minkowski x-x|≤1/(q:ℝ)^2:=by
    rw [val]
    exact dist_of_integer qp bad.1 bad.2
  have sc:M≤(q:ℝ)^2:=by
    dsimp [M,n];rw [Nat.mul_comm 2 e,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast height : (2:ℝ)^e≤q) 2
  have near:=gap.trans (one_div_le_one_div_of_le mp sc)
  have dl:=mul_le_mul_of_nonneg_left (abs_le.mp near).1 mp.le
  have du:=mul_le_mul_of_nonneg_left (abs_le.mp near).2 mp.le
  have unit:M*(1/M)=1:=by field_simp
  obtain ⟨i,hi,fa,fc,l,r⟩:=locate exists_question inside n
  change (i:ℝ)≤M*minkowski x at l
  change M*minkowski x≤(i:ℝ)+1 at r
  have low:(i:ℝ)≤M*x+1:=by linarith only [l,du,unit]
  have high:M*x≤(i:ℝ)+2:=by linarith only [r,dl,unit]
  have winl:(27549:ℝ)≤65536*x:=by
    dsimp [x];rw [←mul_div_assoc];exact (le_div_iff₀ pos).mpr (by exact_mod_cast left.le)
  have winr:65536*x≤(27550:ℝ):=by
    dsimp [x];rw [←mul_div_assoc];exact (div_le_iff₀ pos).mpr (by exact_mod_cast right.le)
  have bp:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  have a:= (div_le_iff₀ bp).mp fa
  have c:= (le_div_iff₀ dp).mp fc
  have an:(vertex n i).1*q≤(vertex n i).2*p:=by
    have aa:((vertex n i).1:ℝ)*q≤(vertex n i).2*p:=by
      dsimp [x] at a
      rw [div_mul_eq_mul_div] at a
      simpa [mul_comm] using (le_div_iff₀ pos).mp a
    exact_mod_cast aa
  have cn:p*(vertex n (i+1)).2≤(vertex n (i+1)).1*q:=by
    dsimp [x] at c
    rw [div_mul_eq_mul_div] at c
    exact_mod_cast (div_le_iff₀ pos).mp c
  refine ⟨i,hi,⟨?_,?_,?_,?_⟩,Shadow.closed_den (oriented n i hi) qp an cn⟩
  · exact_mod_cast (show (27549:ℝ)*2^n≤65536*((i:ℝ)+2) by
      change 27549*M≤_
      nlinarith only [mul_le_mul_of_nonneg_right winl mp.le,high])
  · exact_mod_cast (show 65536*(i:ℝ)≤27550*(2:ℝ)^n+65536 by
      change _≤27550*M+65536
      nlinarith only [mul_le_mul_of_nonneg_right winr mp.le,low])
  · exact_mod_cast (show ((vertex n i).1:ℝ)*2^n≤((i:ℝ)+2)*(vertex n i).2 by
      change _*M≤_
      nlinarith only [mul_le_mul_of_nonneg_right a mp.le,mul_le_mul_of_nonneg_right high bp.le])
  · exact_mod_cast (show (i:ℝ)*(vertex n (i+1)).2≤(2:ℝ)^n*(vertex n (i+1)).1+(vertex n (i+1)).2 by
      change _≤M*_+_
      nlinarith only [mul_le_mul_of_nonneg_right c mp.le,mul_le_mul_of_nonneg_right low dp.le])
#print axioms shell_witness
end MinkowskiSeparation.ShellSearch

