import TwoSwapComparison
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel
open scoped NNReal
noncomputable section

theorem positive_ray (a b c d:ℝ) (bp:0<b) (cp:0<c):
    ∃ z:ℝ,0<z ∧ (a+c*z)*z=b+d*z:=by
  let s:=Real.sqrt ((a-d)^2+4*b*c)
  have sq:s^2=(a-d)^2+4*b*c:=Real.sq_sqrt (by positivity)
  have lim:|a-d| < s:=by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,sq];linarith only [mul_pos bp cp]
  let z:=(s-(a-d))/(2*c)
  have pos:0<z:=div_pos (sub_pos.mpr ((le_abs_self _).trans_lt lim)) (by positivity)
  refine ⟨z,pos,?_⟩
  dsimp [z]
  field_simp [cp.ne']
  nlinarith only [sq]

theorem positive_eigen (w:Word) (fl:Floor 1 w) (det:determinant w=1):
    ∃ z lam:ℝ≥0,0<z ∧ 1<lam ∧ applyWord w (1,z)=scaled lam (1,z) ∧
      lam^2+1=((w.a:ℝ≥0)+w.d)*lam:=by
  obtain ⟨ap,bp,cp,dp⟩:=fl
  have bp':0<(w.b:ℝ):=by exact_mod_cast bp
  have cp':0<(w.c:ℝ):=by exact_mod_cast cp
  obtain ⟨z,zp,h⟩:=positive_ray w.a w.b w.c w.d bp' cp'
  let v:ℝ≥0:=⟨z,zp.le⟩
  let lam:ℝ≥0:=w.a+w.c*v
  have vp:0<v:=zp
  have lp:1<lam:=by
    have ha:1 ≤ (w.a:ℝ≥0):=by exact_mod_cast ap
    exact ha.trans_lt (lt_add_of_pos_right _ (mul_pos (by exact_mod_cast cp : 0<(w.c:ℝ≥0)) vp))
  refine ⟨v,lam,vp,lp,?_,?_⟩
  · ext
    · simp [lam,applyWord,scaled]
    · change (w.b:ℝ)*1+w.d*z=((w.a:ℝ)+w.c*z)*z
      simpa using h.symm
  · apply NNReal.eq
    change ((w.a:ℝ)+w.c*z)^2+1=(w.a+w.d)*((w.a:ℝ)+w.c*z)
    have hd:(w.a:ℤ)*w.d-(w.b:ℤ)*w.c=1:=det
    have hd':(w.a:ℝ)*w.d-(w.b:ℝ)*w.c=1:=by exact_mod_cast hd
    linear_combination (w.c:ℝ)*h-hd'

theorem trace_margin {t l w:ℝ} (eig:l^2+1=t*l) (lp:1<l) (wp:1≤w):
    (w*t^2 < (w+1)^2 ↔ l^2 < w) ∧ ((w+1)^2 < w*t^2 ↔ w < l^2):=by
  have id:l^2*(w*t^2-(w+1)^2)=(l^2-w)*(l^2*w-1):=by
    linear_combination -w*(t*l+l^2+1)*eig
  have lpos:0<l^2:=sq_pos_of_pos (by linarith)
  have lg:1<l^2:=by nlinarith only [lp,mul_pos (sub_pos.mpr lp) (show 0<l+1 by linarith)]
  have fac:0<l^2*w-1:=by
    have q:=mul_le_mul_of_nonneg_left wp lpos.le
    linarith only [q,lg]
  constructor
  · constructor
    · intro h
      have neg:=mul_neg_of_pos_of_neg lpos (sub_neg.mpr h)
      rw [id] at neg
      by_contra! bad
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr bad) fac.le)) neg
    · intro h
      have neg:=mul_neg_of_neg_of_pos (sub_neg.mpr h) fac
      rw [←id] at neg
      by_contra! bad
      exact (not_lt_of_ge (mul_nonneg lpos.le (sub_nonneg.mpr bad))) neg
  · constructor
    · intro h
      have pos:=mul_pos lpos (sub_pos.mpr h)
      rw [id] at pos
      exact sub_pos.mp ((mul_pos_iff_of_pos_right fac).mp pos)
    · intro h
      have pos:=mul_pos (sub_pos.mpr h) fac
      rw [←id] at pos
      exact sub_pos.mp ((mul_pos_iff_of_pos_left lpos).mp pos)

#print axioms positive_eigen
#print axioms trace_margin
end
end MinkowskiSeparation.Swaps.Distortion

