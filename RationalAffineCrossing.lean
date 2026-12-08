import AffineExtremalCoordinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
open scoped Topology

theorem bad_rational_affine {x y : ℝ} (bad : BadlyApproximable x) (A K : ℕ) (B : ℤ)
    (ap : 0 < A) (kp : 0 < K) (eq : (K:ℝ)*y=A*x+B) : BadlyApproximable y := by
  obtain ⟨c,cp,all_⟩:=bad
  have ar : (0:ℝ) < A := by exact_mod_cast ap
  have kr : (0:ℝ) < K := by exact_mod_cast kp
  refine ⟨c/(A*K),div_pos cp (mul_pos ar kr),?_⟩
  intro p q qp
  have qr : (0:ℝ) < q := by exact_mod_cast qp
  have h:=all_ ((K:ℤ)*p-B*q) (A*q) (Nat.mul_pos ap qp)
  push_cast at h
  have fac : (A:ℝ)*(x-((K:ℝ)*p-B*q)/(A*q))=K*(y-p/q) := by
    field_simp
    linear_combination (q:ℝ)*eq.symm
  have e:=congrArg abs fac
  rw [abs_mul,abs_mul,abs_of_pos ar,abs_of_pos kr] at e
  apply (div_le_iff₀ (mul_pos ar kr)).mpr
  calc c ≤ _ := h
       _ = _ := by linear_combination (A:ℝ)*(q:ℝ)^2*e

theorem affine_max_ordinate_not_bad {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (test : finiteRepeatTest) {x A : ℝ} (hx : x∈Ioo (0:ℝ) 1) (ap : 0 < A)
    (peak : IsLocalMax (fun t=>f t-A*t) x) : ¬BadlyApproximable (f x) := by
  intro bad
  obtain ⟨m,z,P,zp,pp,line,val⟩:=affine_max_suffix hf hx ap peak
  have moved:=bad_dilate_sub bad (2^m) (address (f x) m) (Nat.two_pow_pos m)
  push_cast at moved
  change BadlyApproximable (suffixValue (f x) m) at moved
  rw [←val] at moved
  have nd:=nondyadic_at_support hf zp pp line
  obtain ⟨C,bound⟩:=bounded_repeat_excess (supported_ordinate_bounds hf zp.le nd).1 moved
  obtain ⟨_,a,b,t,ab,_,long,same⟩:=(Rotation.finite_iff_supported hf).mp test z P zp pp line nd C
  exact (bound a b t ab same).not_ge long

theorem reflected_affine_max {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x A : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (valley : IsLocalMin (fun t=>f t-A*t) x) :
    IsLocalMax (fun t=>f t-A*t) (1-x) := by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f x-A*x ≤ f v-A*v}∈𝓝 x from valley)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min δ (min x (1-x)),lt_min dp (lt_min hx.1 (sub_pos.mpr hx.2)),?_⟩
  intro y near
  rw [Real.dist_eq] at near
  obtain ⟨lo,hi⟩:=abs_lt.mp (near.trans_le (min_le_right ..))
  have yu : 1-y∈Icc (0:ℝ) 1:=⟨by linarith only [hi,min_le_left x (1-x)],by linarith only [lo,min_le_right x (1-x)]⟩
  have h:=ball (show 1-y∈Metric.ball x δ by
    rw [Metric.mem_ball,Real.dist_eq,show 1-y-x= -(y-(1-x)) by ring,abs_neg]
    exact near.trans_le (min_le_left ..))
  change f x-A*x ≤ f (1-y)-A*(1-y) at h
  have H:=hf.2.2.2.1 (1-y) yu
  rw [show 1-(1-y)=y by ring] at H
  change f y-A*y ≤ f (1-x)-A*(1-x)
  rw [hf.2.2.2.1 x ⟨hx.1.le,hx.2.le⟩]
  linarith only [h,H]

theorem rational_affine_crossing {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    (test : finiteRepeatTest) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (A K : ℕ) (B : ℤ) (ap : 0 < A) (kp : 0 < K) (onLine : (K:ℝ)*f x=A*x+B) :
    ¬(IsLocalMax (fun t=>f t-((A:ℝ)/K)*t) x ∨ IsLocalMin (fun t=>f t-((A:ℝ)/K)*t) x) := by
  have slopePos : 0 < (A:ℝ)/K := by positivity
  rintro (peak|valley)
  · exact affine_max_ordinate_not_bad hf test hx slopePos peak
      (bad_rational_affine (affine_max_bad_abscissa hf hx slopePos peak) A K B ap kp onLine)
  · have peak:=reflected_affine_max hf hx valley
    have hxr:1-x∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr hx.2,by linarith only [hx.1]⟩
    have eq : (K:ℝ)*f (1-x)=A*(1-x)+(((K:ℤ)-A-B:ℤ):ℝ):=by
      rw [hf.2.2.2.1 x ⟨hx.1.le,hx.2.le⟩]
      push_cast
      linarith only [onLine]
    exact affine_max_ordinate_not_bad hf test hxr slopePos peak
      (bad_rational_affine (affine_max_bad_abscissa hf hxr slopePos peak) A K _ ap kp eq)

#print axioms bad_rational_affine
#print axioms rational_affine_crossing
end MinkowskiSeparation.MixedGrowth.Chords

