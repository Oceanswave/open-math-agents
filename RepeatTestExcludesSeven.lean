import ContactRepeatTest
import NativeTangentContact
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set Bisection MinkowskiLocalSlopes.Mesh

theorem badly_reflect {x:ℝ} (bad:BadlyApproximable x):BadlyApproximable (1-x):=by
  obtain ⟨c,cp,all_⟩:=bad
  refine ⟨c,cp,?_⟩
  intro p q qp
  have h:=all_ ((q:ℤ)-p) q qp
  have nz:(q:ℝ)≠0:=by exact_mod_cast qp.ne'
  rw [Int.cast_sub,Int.cast_natCast] at h
  have id:1-x-(p:ℝ)/q= -(x-((q:ℝ)-p)/q):=by field_simp;ring
  rwa [id,abs_neg]

theorem no_tangent_of_test (test:finiteRepeatTest) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {x:ℝ} (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x):
    ¬(IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x):=by
  intro contact
  have bad:=tangent_badly_approximable hf half fx contact
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  rcases contact with peak|valley
  · exact no_local_max_of_test test hf ⟨dom.1,by linarith [half.2]⟩ fx nd bad peak
  · obtain ⟨l,r⟩:=mem_cell.mp (lower_seed hf half fx)
    norm_num [CenterGrowth.Located] at l r
    have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
    exact no_local_max_of_test test hf ⟨by linarith [dom.2],by linarith [half.1]⟩
      (by rw [hf.2.2.2.1 x dom,fx]) (nondyadic_reflect dom.1 nd) (badly_reflect bad)
      (reflected_maximum hf wide fx valley)

theorem two_force_nine_of_test (test:finiteRepeatTest) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    {a b:ℝ} (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (fa:f a=a) (fb:f b=b) (ne:a≠b):hasNine f:=by
  by_contra few
  obtain ⟨x,fx,hx⟩:=canonical_exists hf
  have exclude (y:ℝ) (hy:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (different:y≠x):False:=by
    rcases tangent_of_fewer_than_nine hf fx hx few hy fy different with h|h
    · exact no_tangent_of_test test hf hy fy (Or.inl h.2)
    · exact no_tangent_of_test test hf hy fy (Or.inr h.2)
  by_cases eq:a=x
  · exact exclude b hb fb (by rintro rfl;exact ne eq)
  · exact exclude a ha fa eq

theorem native_contact_test (test:finiteRepeatTest):OMA.R_oeis_a048820_R1_H3_R17.H2:=by
  intro f hf
  rintro ⟨y,wy,fy,h⟩
  apply no_tangent_of_test test hf ⟨by linarith [wy.1],by linarith [wy.2]⟩ fy
  exact h.imp And.left And.left

#print axioms no_tangent_of_test
#print axioms two_force_nine_of_test
#print axioms native_contact_test
end MinkowskiSeparation.MixedGrowth.Chords

