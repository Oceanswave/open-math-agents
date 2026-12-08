import DescendingPeriodicBlocks
import RecurrentRationalWitness
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

noncomputable def criticalRatio:ℝ:=(11+Real.sqrt 226)/5
noncomputable def criticalScore:ℝ:=criticalRatio/(1+criticalRatio^2)

theorem ratio_polynomial : 5*criticalRatio^2=22*criticalRatio+21 ∧ 5<criticalRatio := by
  have e:=Real.sq_sqrt (show (0:ℝ)≤226 by norm_num)
  have pos:=Real.sqrt_nonneg (226:ℝ)
  unfold criticalRatio
  constructor
  · nlinarith only [e]
  · nlinarith only [e,pos]

theorem score_polynomial : 1160*criticalScore^2+352*criticalScore=105 ∧ 0<criticalScore := by
  obtain ⟨eq,p⟩:=ratio_polynomial
  have d:0<1+criticalRatio^2:=by positivity
  unfold criticalScore
  constructor
  · field_simp [d.ne']
    linear_combination (-21*criticalRatio^2-22*criticalRatio+5)*eq
  · exact div_pos (by linarith only [p]) d

theorem score_test {z:ℝ} (pos:0≤z):
    z < criticalScore ↔ 1160*z^2+352*z < 105 := by
  obtain ⟨eq,cp⟩:=score_polynomial
  constructor
  · intro h
    nlinarith only [eq,h,mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg cp pos)]
  · contrapose!
    intro h
    nlinarith only [eq,h,mul_nonneg (sub_nonneg.mpr h) (add_nonneg pos cp.le)]

theorem critical_shape {n i:ℕ} (wide:¬narrowRatio criticalRatio n i) :
    let b:ℝ:=(mesh n i).b
    let d:ℝ:=(mesh n i).d
    b*d≤criticalScore*(b^2+d^2) := by
  let b:ℝ:=(mesh n i).b
  let d:ℝ:=(mesh n i).d
  have bp:0<b:=by dsimp [b];exact_mod_cast positive n i
  have dp:0<d:=by dsimp [d];exact_mod_cast positive n (i+1)
  change ¬(b<criticalRatio*d ∧ d<criticalRatio*b) at wide
  have big:1≤criticalRatio:=by linarith only [ratio_polynomial.2]
  have D:0<1+criticalRatio^2:=by positivity
  have bound {x y:ℝ} (xp:0<x) (w:criticalRatio*x≤y):x*y≤criticalScore*(x^2+y^2):=by
    have s:=ratio_bound xp.le (by norm_num : (0:ℝ)<1) big (by simpa only [one_mul] using w : criticalRatio*x≤1*y)
    unfold criticalScore
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ D).mpr
    linarith only [s]
  dsimp only
  by_cases h:b<criticalRatio*d
  · exact bound bp (le_of_not_gt (fun w=>wide ⟨h,w⟩))
  · simpa only [mul_comm d b,add_comm (d^2) (b^2)] using bound dp (le_of_not_gt h)

theorem critical_hit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (rev:reversedEdge n i)
    (wide:¬narrowRatio criticalRatio n i):
    ∃ j∈({i,i+1}:Finset ℕ),(vertex n j).2^2*|f (point n j)-point n j|<criticalScore := by
  have bp:0<((vertex n i).2:ℝ):=by exact_mod_cast positive n i
  have dp:0<((vertex n (i+1)).2:ℝ):=by exact_mod_cast positive n (i+1)
  let L:=|f (point n i)-point n i|
  let R:=|f (point n (i+1))-point n (i+1)|
  have s:=reverse_error_sum hf rev
  have room:L+R<1/((vertex n i).2*(vertex n (i+1)).2:ℝ):=by
    dsimp [L,R];linarith only [s,show 0<1/(2:ℝ)^n by positivity]
  rcases balanced_endpoint_bound bp dp room (critical_shape wide) with a|b
  · exact ⟨i,by simp,a⟩
  · exact ⟨i+1,by simp,b⟩

theorem critical_rationals {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (rev:reversedRow) (Q:ℕ):
    ∃ p q:ℕ,Q < q ∧ p.Coprime q ∧ (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7) ∧
      (q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q| < criticalScore := by
  obtain ⟨n,i,edge⟩:=integer_row_adjacent.mp rev
  obtain ⟨e,big⟩:=ratio_polynomial
  obtain ⟨k,late,wide⟩:=recurrent_wide_ratio e.le big edge (Q+2^Q)
  let m:=n+k
  let u:=descent n i k
  have w:reversedEdge m u:=descent_reversed edge k
  obtain ⟨j,mem,small⟩:=critical_hit hf w wide
  have size:=arithmetic_height w
  have bound {q:ℕ} (h:m+2<q+2^q):Q < q:=by
    by_contra! low;have P:2^q≤2^Q:=Nat.pow_le_pow_right (by decide) low;dsimp[m] at h;omega
  obtain ⟨copL,copR⟩:=coprime_endpoints (oriented m u w.1)
  obtain ⟨l,r,_,_⟩:=(vertex_comparison hf m u (u+1) w.1.le w.1).mp w.2
  have mono:=point_order (Nat.le_succ u) w.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨_,_,bound size.1,copL,⟨l,mono.trans_lt r⟩,small⟩
  · exact ⟨_,_,bound size.2,copR,⟨l.trans_le mono,r⟩,small⟩

#print axioms ratio_polynomial
#print axioms score_polynomial
#print axioms score_test
#print axioms critical_shape
#print axioms critical_rationals
end MinkowskiSeparation.MixedGrowth.Chords

