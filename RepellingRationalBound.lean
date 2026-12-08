import OneSidedCubicGap
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem repelling_cubic_interval {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a lo hi:ℝ} (nonneg:0≤lo) (upper:hi≤1)
    (half:x∈Ioo lo hi) (no:∀ (z:ℚ),lo<(z:ℝ) → (z:ℝ)<hi → f z≠z) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):
    ∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  let δ:=min (x-lo) (min (hi-x) (x-a))
  have dp:0<δ:=lt_min (sub_pos.mpr half.1) (lt_min (sub_pos.mpr half.2) (sub_pos.mpr ax))
  obtain ⟨Q,large⟩:=exists_nat_gt (4/δ)
  refine ⟨Q+1,?_⟩
  intro p q late cop
  have qp:0<q:=by omega
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  have q1:1≤(q:ℝ):=by exact_mod_cast qp
  have div_lt:4/δ<(q:ℝ):=large.trans_le (by exact_mod_cast (by omega : Q≤q))
  have neighborhood:4/(q:ℝ)<δ:=(div_lt_iff₀ qr).mpr (by linarith only [(div_lt_iff₀ dp).mp div_lt])
  have dn:δ≤x-lo:=min_le_left .. 
  have dh:δ≤hi-x:=(min_le_right ..).trans (min_le_left ..)
  have da:δ≤x-a:=(min_le_right ..).trans (min_le_right ..)
  by_contra! small
  have sep:1/(4*(q:ℝ)^3)≤1/q:=by
    apply one_div_le_one_div_of_le qr
    nlinarith only [q1,mul_le_mul_of_nonneg_right q1 qr.le,mul_le_mul_of_nonneg_right q1 (sq_nonneg (q:ℝ))]
  have near:=abs_lt.mp (small.trans_le sep)
  have four:4/(q:ℝ)=4*(1/q):=by ring
  rw [four] at neighborhood
  let r:ℝ:=(p:ℝ)/q
  change -(1/(q:ℝ))<x-r ∧ x-r<1/(q:ℝ) at near
  have inv:0<1/(q:ℝ):=by positivity
  have rpos:lo<r:=by linarith only [near.2,neighborhood,dn,inv]
  have rup:r<hi:=by linarith only [near.1,neighborhood,dh,inv]
  have ar:a<r-1/(q:ℝ):=by linarith only [near.2,neighborhood,da,inv]
  have pp:0<p:=by
    apply Nat.pos_of_ne_zero
    intro eq
    have z:r=0:=by simp [r,eq]
    linarith only [rpos,z,nonneg]
  have pq:p<q:=by
    have v:(p:ℝ)/q<1:=rup.trans_le upper
    exact_mod_cast (div_lt_one qr).mp v
  obtain ⟨n,j,sz,birth,center⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz center
  let idx:=2*j
  let N:=n+1
  have rat:point N (idx+1)=r:=birth
  have fixedNe:f (point N (idx+1))≠point N (idx+1):=by
    let z:ℚ:=(p:ℚ)/q
    have cast:(z:ℝ)=r:=by simp [z,r]
    rw [rat,←cast]
    exact no z (by rwa [cast]) (by rwa [cast])
  have close:|x-point N (idx+1)|<1/((q:ℝ)^2*(q+1)):=by
    rw [rat]
    apply small.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg (q:ℝ)),pow_pos qr 3]
  have window:=left_window fit center ld close
  have start:a < point N idx:=lt_of_lt_of_le (by simpa only [rat] using ar : a<point N (idx+1)-1/(q:ℝ)) window.1
  have nearCenter:a<point N (idx+1):=by rw [rat];linarith only [ar,inv]
  have bound:=cubic_vertex hf ⟨nonneg.trans half.1.le,half.2.le.trans upper⟩ fx fit center ld rd fixedNe (repl _ start) (repl _ nearCenter)
  rw [rat] at bound
  exact (not_lt_of_ge bound) small

theorem repelling_cubic {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):
    ∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|:=by
  apply repelling_cubic_interval hf le_rfl (by norm_num : (1/2:ℝ)≤1) half _ fx ax repl
  intro z lo hi fixed
  exact (Orbit.left_irrational hf ⟨lo,hi⟩ fixed) ⟨z,rfl⟩

#print axioms repelling_cubic
end MinkowskiSeparation.MixedGrowth
