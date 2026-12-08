import OptimalContinuantRate
import ContinuedRunCriterion
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set Finset
noncomputable def runThreshold:ℝ:=2-Real.log 2/(2*Real.log sharpRate)

theorem log_positive:0 < Real.log sharpRate:=Real.log_pos (lt_of_lt_of_le
  (by norm_num : (1:ℝ)<124544/100000) parameter_intervals.1)

theorem scaled_positive:0 < 4*Real.log sharpRate-Real.log 2:=by
  have bound:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤124544/100000) parameter_intervals.1 4
  have cmp:(2:ℝ)<sharpRate^4:=lt_of_lt_of_le (by norm_num) bound
  have h:=Real.log_lt_log (by norm_num : (0:ℝ)<2) cmp
  rw [Real.log_pow] at h
  norm_num at h;linarith only [h]

theorem log_budget {rs:List ℕ} {K:ℕ} (pos:∀r∈rs,0<r) (cap:(den rs).1^2≤K*2^rs.sum):
    (4*Real.log sharpRate-Real.log 2)*(rs.sum:ℝ) ≤
    (2*Real.log sharpRate)*(repeats rs:ℝ)+Real.log ((K:ℝ)+1):=by
  have ap:0<sharpRate:=lt_of_lt_of_le (by norm_num : (0:ℝ)<124544/100000) parameter_intervals.1
  have lo:=pow_le_pow_left₀ (pow_pos ap (score rs)).le (sharp_lower rs pos) 2
  have hi:((den rs).1:ℝ)^2≤(K:ℝ)*2^rs.sum:=by exact_mod_cast cap
  have more:(K:ℝ)*2^rs.sum≤((K:ℝ)+1)*2^rs.sum:=by gcongr <;> linarith
  have log_:=Real.log_le_log (pow_pos (pow_pos ap _) 2) (lo.trans (hi.trans more))
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at log_
  have id:(score rs:ℝ)+(repeats rs:ℝ)=2*(rs.sum:ℝ):=by exact_mod_cast score_balance rs pos
  norm_num only [Nat.cast_ofNat] at log_
  nlinarith only [log_,congrArg (fun a:ℝ=>a*(2*Real.log sharpRate)) id]

theorem sharp_binary_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ C:ℝ,∀ n:ℕ,runThreshold*(n:ℝ) ≤ (constantWindows x n:ℝ)+C:=by
  obtain ⟨x,mem,fx,K,cap⟩:=MinkowskiSeparation.CenterGrowth.bounded_witness hf ha hb ab fa fb
  refine ⟨x,mem,fx,Real.log ((K:ℝ)+1)/(2*Real.log sharpRate),?_⟩
  intro n
  let m:=n+2
  let i:=indexAt x m
  have xp:0≤x:=ha.1.le.trans mem.1
  have xu:x<1:=by linarith [mem.2,hb.2]
  have p:0≤(2:ℝ)^m*x:=mul_nonneg (by positivity) xp
  have loc:Located m i x:=⟨Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
  have fit:i<2^m:=by apply (Nat.floor_lt p).mpr;push_cast;simpa using mul_lt_mul_of_pos_left xu (by positivity : (0:ℝ)<2^m)
  obtain ⟨bit,rs,pos,len,code⟩:=represent m i fit
  have mx:=maximum rs bit pos
  rw [len,code] at mx
  have c:=cap m i fit loc
  change (max (mesh m i).b (mesh m i).d)^2≤_ at c
  rw [mx] at c
  have budget:=log_budget pos (len ▸ c)
  rw [len] at budget
  have cnt:=repeats_count rs bit pos
  rw [len,code] at cnt
  change repeats rs=insideCount 3 (n+2) (indexAt x (n+2))+insideCount 4 (n+2) (indexAt x (n+2)) at cnt
  rw [count_floor _ _ _ (by decide),count_floor _ _ _ (by decide),show n+2+1-3=n by omega] at cnt
  have lower:windowSum 4 x (n+2+1-4)≤windowSum 4 x n:=by
    apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _;exact Nat.zero_le _
  have tall:repeats rs≤constantWindows x n:=by
    rw [equal_digit_count,sum_add_distrib];change _≤windowSum 3 x n+windowSum 4 x n
    omega
  have le:(repeats rs:ℝ)≤constantWindows x n:=by exact_mod_cast tall
  have lowerN:(n:ℝ) ≤ m:=by dsimp [m];push_cast;linarith
  have l:=mul_le_mul_of_nonneg_left lowerN scaled_positive.le
  have r:=mul_le_mul_of_nonneg_left le (by linarith only [log_positive] : 0≤2*Real.log sharpRate)
  have dpos:0<2*Real.log sharpRate:=by linarith only [log_positive]
  have A:(4*Real.log sharpRate-Real.log 2)*(n:ℝ) ≤ (2*Real.log sharpRate)*(constantWindows x n:ℝ)+Real.log ((K:ℝ)+1):=by linarith only [l,budget,r]
  calc
    _ = ((4*Real.log sharpRate-Real.log 2)*(n:ℝ))/(2*Real.log sharpRate):=by unfold runThreshold;field_simp [log_positive.ne'] <;> ring
    _ ≤ _:=div_le_div_of_nonneg_right A dpos.le
    _ = _:=by field_simp [log_positive.ne'] <;> ring

#print axioms log_budget
#print axioms sharp_binary_witness
end MinkowskiSeparation.RunGrowth.Continuant

