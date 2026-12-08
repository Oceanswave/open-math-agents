import RunWordCounting
import RunContinuantObstruction
import GaussEqualRunSum
import EqualRunFixed
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set Finset

theorem count_floor (x:ℝ) (w n:ℕ) (pos:0<w):insideCount w n (indexAt x n)=windowSum w x (n+1-w):=by
  induction n with
  | zero=>by_cases h:w=1 <;> simp [insideCount,windowSum,h,show 1-w=0 by omega]
  | succ n ih=>
    rw [insideCount,show indexAt x (n+1)/2=indexAt x n from index_truncate x n 1,ih]
    by_cases j:w≤n+1
    · rw [if_pos j,show n+1+1-w=(n+1-w)+1 by omega]
      simp only [windowSum,sum_range_succ,equalAt,show n+1-w+w=n+1 by omega]
    · rw [if_neg j]
      simp only [show n+1-w=0 by omega,show n+1+1-w=0 by omega,Nat.add_zero]

theorem at_actual_prefix {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x)
    (heavy:heavyRepeats x):∃ N:ℕ,∀ n≥N,21*n<50*constantWindows x n:=by
  obtain ⟨N,late⟩:=heavy
  refine ⟨N,?_⟩
  intro n high
  obtain ⟨bit,rs,pos,len,_,loc,yes⟩:=late (n+2) (by omega)
  have odd:=MinkowskiLocalSlopes.Mesh.Orbit.left_irrational hf hx fx
  have mul:Irrational ((2:ℝ)^(n+2)*x):=by simpa using odd.natCast_mul (Nat.two_pow_pos (n+2)).ne'
  have strict:(2:ℝ)^(n+2)*x<(index bit rs:ℝ)+1:=by
    refine lt_of_le_of_ne loc.2 ?_
    simpa only [Nat.cast_add,Nat.cast_one] using mul.ne_nat (index bit rs+1)
  have idx:indexAt x (n+2)=index bit rs:=(Nat.floor_eq_iff (mul_nonneg (by positivity) hx.1.le)).mpr ⟨loc.1,strict⟩
  have cnt:=repeats_count rs bit pos
  rw [len,←idx,count_floor _ _ _ (by decide),count_floor _ _ _ (by decide)] at cnt
  have totals:constantWindows x n=windowSum 3 x n+windowSum 4 x n:=by rw [equal_digit_count];simp [windowSum,sum_add_distrib]
  have lower:windowSum 4 x (n+2+1-4)≤windowSum 4 x n:=by
    apply sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _;exact Nat.zero_le _
  rw [show n+2+1-3=n by omega] at cnt
  rw [totals]
  omega

theorem binary_excess {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ N:ℕ,∀ n≥N,21*n<50*constantWindows x n:=by
  obtain ⟨x,mem,fx,h⟩:=heavy_witness hf ha hb ab fa fb
  exact ⟨x,mem,fx,at_actual_prefix hf ⟨ha.1.trans_le mem.1,mem.2.trans_lt hb.2⟩ fx h⟩

theorem five_of_binary_dips (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → ∀ N:ℕ,∃ n≥N,50*constantWindows x n≤21*n):type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  rintro ⟨a,wa,b,wb,ab,fa,fb⟩
  have half {v:ℝ} (hv:v∈Ioo (5/12:ℝ) (3/7)):v∈Ioo (0:ℝ) (1/2):=⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨x,mem,fx,N,all_⟩:=binary_excess hf (half wa) (half wb) ab fa fb
  obtain ⟨n,hn,low⟩:=each f hf x ⟨wa.1.trans_le mem.1,mem.2.trans_lt wb.2⟩ fx N
  exact (not_lt_of_ge low) (all_ n hn)

#print axioms at_actual_prefix
#print axioms binary_excess
#print axioms five_of_binary_dips
end MinkowskiSeparation.RunGrowth.Continuant

