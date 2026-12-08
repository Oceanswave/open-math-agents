import RunContinuantGrowth
import FixedRunFrequency
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiSeparation.CenterGrowth MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem exact_run_excess (K:ℕ):∃ N:ℕ,∀ rs:List ℕ,(∀ r∈rs,0<r) → N≤rs.sum →
    (den rs).1^2≤K*2^rs.sum → 21*rs.sum<50*repeats rs:=by
  let D:ℚ:=rate^158/2^50
  have gt:1<D:=by decide +kernel
  have rate1:1≤rate:=by norm_num [rate]
  obtain ⟨N,far⟩:=pow_unbounded_of_one_lt ((K:ℚ)^50) gt
  refine ⟨N,?_⟩
  intro rs pos big cap
  by_contra! low
  have id:=score_balance rs pos
  have bound:79*rs.sum≤50*score rs:=by omega
  have product:rate^(score rs*2)≤(K:ℚ)*2^rs.sum:=by
    rw [pow_mul]
    apply (pow_le_pow_left₀ (by positivity) (lower_den rs pos) 2).trans
    exact_mod_cast cap
  have hi:=pow_le_pow_left₀ (show 0≤rate^(score rs*2) by positivity) product 50
  rw [←pow_mul,mul_pow,←pow_mul] at hi
  have part:rate^(158*rs.sum)≤rate^(score rs*2*50):=pow_le_pow_right₀ rate1 (by omega)
  have stop:D^rs.sum≤(K:ℚ)^50:=by
    unfold D
    rw [div_pow,←pow_mul,←pow_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [Nat.mul_comm 50 rs.sum] using part.trans hi
  exact (not_lt_of_ge ((pow_le_pow_right₀ gt.le big).trans stop)) far

def heavyRepeats (x:ℝ):Prop:=∃ N:ℕ,∀ n≥N,∃ bit:Bool,∃ rs:List ℕ,
    (∀ r∈rs,0<r) ∧ rs.sum=n ∧ index bit rs<2^n ∧ Located n (index bit rs) x ∧ 21*n<50*repeats rs

theorem heavy_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ heavyRepeats x:=by
  obtain ⟨z,zab,fz,K,cap⟩:=MinkowskiSeparation.CenterGrowth.bounded_witness hf ha hb ab fa fb
  obtain ⟨N,late⟩:=exact_run_excess K
  refine ⟨z,zab,fz,N,?_⟩
  intro n large
  have iz:z∈Icc (0:ℝ) 1:=⟨ha.1.le.trans zab.1,by linarith [zab.2,hb.2]⟩
  obtain ⟨i,hi,_,_,left,right⟩:=locate hf iz n
  rw [fz] at left right
  have loc:Located n i z:=⟨left,right⟩
  obtain ⟨bit,rs,pos,len,code⟩:=represent n i hi
  have mx:=maximum rs bit pos
  rw [len,code] at mx
  have c:=cap n i hi loc
  change (max (mesh n i).b (mesh n i).d)^2≤_ at c
  rw [mx] at c
  exact ⟨bit,rs,pos,len,code ▸ hi,code ▸ loc,len ▸ late rs pos (len ▸ large) (len ▸ c)⟩

#print axioms exact_run_excess
#print axioms heavy_witness
end MinkowskiSeparation.RunGrowth.Continuant

