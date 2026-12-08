import RepeatTestExcludesSeven
import FixedContactParameters
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem bad_dilate_sub {x : ℝ} (bad : BadlyApproximable x) (A j : ℕ) (pos : 0 < A) :
    BadlyApproximable ((A:ℝ)*x-j) := by
  obtain ⟨c,cp,all_⟩:=bad
  have ap:(0:ℝ) < A:=by exact_mod_cast pos
  refine ⟨c/A,div_pos cp ap,?_⟩
  intro p q qp
  have qr:(0:ℝ) < q:=by exact_mod_cast qp
  have h:=all_ (p+(j:ℤ)*q) (A*q) (Nat.mul_pos pos qp)
  push_cast at h
  have eq:(A:ℝ)*x-j-p/q=A*(x-(p+j*q)/(A*q)):=by field_simp;ring
  rw [eq,abs_mul,abs_of_pos ap]
  apply (div_le_iff₀ ap).mpr
  linarith only [h]

theorem support_at_fixed_max {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (unit : x∈Ico (0:ℝ) 1) (fx : f x=x) (nd : Nondyadic x) (bad : BadlyApproximable x)
    (peak : IsLocalMax (fun t=>f t-t) x) :
    ∃ z slope_ : ℝ,0 < z ∧ 0 < slope_ ∧ Supports (ordinate f) z slope_ ∧ BadlyApproximable (ordinate f z) := by
  obtain ⟨m,support⟩:=eventual_support hf unit fx nd peak
  let s:=mesh m (address x m)
  let z:=param s x
  obtain ⟨zp,atX,line⟩:=support m le_rfl
  have fit:address x m < 2^m:=(fixed_interior hf unit fx nd m).1
  have b:0 < s.b:=positive m _
  have sp:0 < slope s z:=by
    unfold slope weight
    have mp:0 < (s.m:ℝ):=by change 0 < ((2^m:ℕ):ℝ);positivity
    have bp:(0:ℝ) < s.b:=by exact_mod_cast b
    change 0 < z at zp
    positivity
  have value:((s.m:ℝ)*f (ray s z))=s.j+ordinate f z:=
    Chart.mesh_conjugacy m _ fit f hf 1 z (by norm_num) zp.le (by linarith only [zp])
  change ray s z=x at atX
  rw [atX,fx] at value
  have eq:ordinate f z=(s.m:ℝ)*x-s.j:=by linarith only [value]
  exact ⟨z,slope s z,zp,sp,line,eq ▸ bad_dilate_sub bad s.m s.j (Nat.two_pow_pos m)⟩

theorem support_at_fixed_contact {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (win : x∈Ioo (5/12:ℝ) (3/7)) (fx : f x=x)
    (contact : IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) :
    ∃ z slope_ : ℝ,0 < z ∧ 0 < slope_ ∧ Supports (ordinate f) z slope_ ∧ BadlyApproximable (ordinate f z) := by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [win.1],by linarith [win.2]⟩
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have bad:=tangent_badly_approximable hf half fx contact
  have nd:Nondyadic x:=fun n i=>Orbit.no_left_dyadic hf half fx n i
  rcases contact with peak|valley
  · exact support_at_fixed_max hf ⟨dom.1,by linarith [half.2]⟩ fx nd bad peak
  · have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [win.1],by linarith [win.2]⟩
    exact support_at_fixed_max hf ⟨by linarith [dom.2],by linarith [half.1]⟩
      (by rw [hf.2.2.2.1 x dom,fx]) (nondyadic_reflect dom.1 nd) (badly_reflect bad)
      (reflected_maximum hf wide fx valley)

#print axioms bad_dilate_sub
#print axioms support_at_fixed_contact
end MinkowskiSeparation.MixedGrowth.Chords

