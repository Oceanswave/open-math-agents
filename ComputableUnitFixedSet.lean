import CertifiedDyadicFrontier
namespace MinkowskiSeparation.Bisection.Occupancy.SeedNode
open Set OMA.S_oeis_a048820 MixedGrowth.Chords

def unitSamples (n:ℕ):Finset ℚ:=
  (lowerSamples n ∪ (lowerSamples n).image (fun q=>1-q)) ∪ {0,1/2,1}

private theorem seed_half {f:ℝ→ℝ} {x:ℝ} (h:x∈seedFixed f):x∈Ioo (0:ℝ) (1/2):=
  ⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩

private theorem reflect_unit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (h:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):1-x∈unitFixed f:=by
  have hx:x∈Icc (0:ℝ) 1:=⟨h.1.le,by linarith only [h.2]⟩
  exact ⟨⟨by linarith only [hx.2],by linarith only [hx.1]⟩,by rw [hf.2.2.2.1 x hx,fx]⟩

private theorem reflect_dist (a b:ℝ):dist (1-a) (1-b)=dist a b:=by
  rw [Real.dist_eq,Real.dist_eq,show 1-a-(1-b)= -(a-b) by ring,abs_neg]

theorem unit_sample_coverage {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ) {x:ℝ} (hx:x∈unitFixed f):
    ∃q∈unitSamples n,dist x (q:ℝ)≤1/(2:ℝ)^(17+n):=by
  rcases reflected_cover hf hx with (a|⟨y,b,rfl⟩)|c
  · obtain ⟨q,m,d⟩:=sample_near_fixed hf (seed_half a) a.2 n
    exact ⟨q,Finset.mem_union_left _ (Finset.mem_union_left _ m),d⟩
  · obtain ⟨q,m,d⟩:=sample_near_fixed hf (seed_half b) b.2 n
    exact ⟨1-q,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q,m,rfl⟩)),by
      simpa only [Rat.cast_sub,Rat.cast_one,reflect_dist] using d⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at c
    rcases c with rfl|rfl|rfl
    · exact ⟨0,Finset.mem_union_right _ (by simp),by norm_num⟩
    · exact ⟨1/2,Finset.mem_union_right _ (by simp),by norm_num⟩
    · exact ⟨1,Finset.mem_union_right _ (by simp),by norm_num⟩

theorem unit_sample_accuracy {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n:ℕ} {q:ℚ} (h:q∈unitSamples n):
    ∃x∈unitFixed f,dist (q:ℝ) x≤1/(2:ℝ)^(17+n):=by
  rcases Finset.mem_union.mp h with h|triv
  · rcases Finset.mem_union.mp h with a|b
    · obtain ⟨x,w,fx,d⟩:=fixed_near_sample hf a
      exact ⟨x,⟨⟨w.1.le,by linarith only [w.2]⟩,fx⟩,d⟩
    · obtain ⟨p,m,rfl⟩:=Finset.mem_image.mp b
      obtain ⟨x,w,fx,d⟩:=fixed_near_sample hf m
      exact ⟨1-x,reflect_unit hf w fx,by simpa only [Rat.cast_sub,Rat.cast_one,reflect_dist] using d⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at triv
    have mid:f (1/2)=1/2:=by
      have r:=hf.2.2.2.1 (1/2) (by norm_num)
      norm_num at r
      linarith
    rcases triv with rfl|rfl|rfl
    · exact ⟨0,⟨by norm_num,hf.2.1⟩,by norm_num⟩
    · exact ⟨1/2,⟨by norm_num,mid⟩,by norm_num⟩
    · exact ⟨1,⟨by norm_num,hf.2.2.1⟩,by norm_num⟩

theorem unit_fixed_hausdorff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    Metric.hausdorffDist (unitFixed f) ((fun q:ℚ=>(q:ℝ)) '' (↑(unitSamples n):Set ℚ))≤1/(2:ℝ)^(17+n):=by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨q,m,d⟩:=unit_sample_coverage hf n hx
    exact ⟨q,⟨q,m,rfl⟩,d⟩
  · rintro _ ⟨q,m,rfl⟩
    exact unit_sample_accuracy hf m

#print axioms unit_sample_coverage
#print axioms unit_sample_accuracy
#print axioms unit_fixed_hausdorff
end MinkowskiSeparation.Bisection.Occupancy.SeedNode

