import ActualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open Filter Set
open scoped Topology

def form (A B C u v:ℝ) : ℝ:=A*u^2+B*u*v+C*v^2

theorem axis_nonnegative (A B C:ℝ) (h:∀ t:ℝ,0 < t → 0 < form A B C 1 t) : 0≤ A := by
  have lim:Tendsto (fun t:ℝ=>form A B C 1 t) (𝓝[>] (0:ℝ)) (𝓝 (form A B C 1 0)):=by
    apply ContinuousWithinAt.tendsto
    unfold form;fun_prop
  have pos:∀ᶠ t in 𝓝[>] (0:ℝ),0≤ form A B C 1 t:=
    Filter.mem_of_superset self_mem_nhdsWithin (fun t ht=>(h t ht).le)
  have v:=ge_of_tendsto lim pos
  simpa [form] using v

theorem strict_quadratic (A B C:ℝ) :
    (∀ u v:ℝ,0 < u → 0 < v → 0 < form A B C u v) ↔
    0≤ A ∧ 0≤ C ∧ ((0≤ B ∧ 0 < A+B+C) ∨ B^2 < 4*A*C) := by
  constructor
  · intro h
    have left:=axis_nonnegative A B C (fun t ht=>h 1 t (by norm_num) ht)
    have right:=axis_nonnegative C B A (fun t ht=>by
      have q:=h t 1 ht (by norm_num);unfold form at *;linarith only [q])
    refine ⟨left,right,?_⟩
    rcases le_or_gt 0 B with pos|neg
    · exact Or.inl ⟨pos,by simpa [form] using h 1 1 (by norm_num) (by norm_num)⟩
    · right
      have cp:0 < C:=by
        by_contra! z
        have eq:C=0:=by linarith
        let v:=(A+1)/(-B)
        have vp:0 < v:=div_pos (by linarith only [left]) (neg_pos.mpr neg)
        have bad:=h 1 v (by norm_num) vp
        have id:(-B)*v=A+1:=by dsimp[v];field_simp [ne_of_lt neg]
        simp only [form,one_pow,mul_one,eq,zero_mul,add_zero] at bad
        linarith only [bad,id]
      have val:=h (2*C) (-B) (by positivity) (neg_pos.mpr neg)
      have id:form A B C (2*C) (-B)=C*(4*A*C-B^2):=by unfold form;ring
      rw [id] at val
      exact sub_pos.mp ((mul_pos_iff_of_pos_left cp).mp val)
  · rintro ⟨a,c,good⟩ u v up vp
    rcases good with ⟨b,nonzero⟩|disc
    · have X:=mul_nonneg a (sq_nonneg u)
      have Y:=mul_nonneg (mul_nonneg b up.le) vp.le
      have Z:=mul_nonneg c (sq_nonneg v)
      unfold form
      rcases lt_or_eq_of_le a with ap|az
      · linarith only [mul_pos ap (sq_pos_of_pos up),Y,Z]
      rcases lt_or_eq_of_le c with cp|cz
      · linarith only [mul_pos cp (sq_pos_of_pos vp),Y,X]
      have bp:0 < B:=by linarith only [az,cz,nonzero]
      linarith only [mul_pos (mul_pos bp up) vp,X,Z]
    · have cp:0 < C:=by
        by_contra! z
        have e:C=0:=by linarith
        rw [e,mul_zero] at disc;linarith only [sq_nonneg B,disc]
      have id:4*C*form A B C u v=(2*C*v+B*u)^2+(4*A*C-B^2)*u^2:=by unfold form;ring
      have good:=mul_pos (sub_pos.mpr disc) (sq_pos_of_pos up)
      exact (mul_pos_iff_of_pos_left (show 0 < 4*C by positivity)).mp (by
        rw [id];linarith only [sq_nonneg (2*C*v+B*u),good])

def strictCone (A B C:ℤ) : Bool :=
  decide (0≤ A ∧ 0≤ C ∧ ((0≤ B ∧ 0 < A+B+C) ∨ B^2 < 4*A*C))

theorem strictCone_iff (A B C:ℤ) : strictCone A B C=true ↔
    ∀ u v:ℝ,0 < u → 0 < v → 0 < form A B C u v := by
  rw [strict_quadratic,strictCone,decide_eq_true_eq]
  norm_cast

#print axioms strict_quadratic
#print axioms strictCone_iff
end MinkowskiSeparation.MixedGrowth.Chords.Swap

