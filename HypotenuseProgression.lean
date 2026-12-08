import DiagonalQuarticCovers
namespace PowerfulEuclid.CongruentFilter

/-- A common denominator for the three squares obtained from a rational triangle. -/
def progression (b:ℕ):Prop:=∃x y z w:ℕ,0<x ∧ 0<z ∧ y.Coprime x ∧
  z^2+2*b*x^2=y^2 ∧ y^2+2*b*x^2=w^2

theorem triangle_legs_differ {a d c:ℚ} (ap:0<a) (right:a^2+d^2=c^2):a≠d:=by
  rintro rfl
  have sq:IsSquare (2:ℕ):=Rat.isSquare_natCast_iff.mp ⟨c/a,by
    push_cast
    field_simp [ap.ne']
    nlinarith only [right]⟩
  obtain ⟨k,h⟩:=sq
  have small:k≤1:=by by_contra! big;nlinarith [Nat.zero_le (k-2), Nat.mul_le_mul big big]
  interval_cases k <;> omega

theorem triangle_progression {b:ℕ} (bp:0<b):triangle b ↔ progression b:=by
  have bq:0<(b:ℚ):=by exact_mod_cast bp
  constructor
  · rintro ⟨a,d,c,ap,dp,cp,right,area⟩
    let t:=c/2
    let x:=t.den
    let y:=t.num.natAbs
    have tp:0<t:=by dsimp[t];positivity
    have xp:0<x:=t.den_pos
    have xq:0<(x:ℚ):=by exact_mod_cast xp
    have un:(y:ℤ)=t.num:=Int.natAbs_of_nonneg (Rat.num_pos.mpr tp).le
    have frac:(y:ℚ)/x=t:=by
      have e:(y:ℚ)=(t.num:ℚ):=by exact_mod_cast un
      rw [e];exact t.num_div_den
    have yc:(y:ℚ)=c*(x:ℚ)/2:=by
      have h:=(div_eq_iff xq.ne').mp frac
      dsimp[t] at h;linarith
    have lower:((y:ℚ)^2-2*b*x^2)=((a-d)*x/2)^2:=by
      rw [yc]
      linear_combination (-(x:ℚ)^2/4)*right + ((x:ℚ)^2/2)*area
    have upper:((y:ℚ)^2+2*b*x^2)=((a+d)*x/2)^2:=by
      rw [yc]
      linear_combination (-(x:ℚ)^2/4)*right - ((x:ℚ)^2/2)*area
    have lp:0<(y:ℚ)^2-2*b*x^2:=by
      rw [lower];exact sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr (triangle_legs_differ ap right)) xq.ne') (by norm_num))
    have lt:2*b*x^2<y^2:=by exact_mod_cast (sub_pos.mp lp)
    have lo:IsSquare (y^2-2*b*x^2):=Rat.isSquare_natCast_iff.mp ⟨_,by
      push_cast [Nat.cast_sub lt.le];simpa [←sq] using lower⟩
    have hi:IsSquare (y^2+2*b*x^2):=Rat.isSquare_natCast_iff.mp ⟨_,by
      push_cast;simpa [←sq] using upper⟩
    obtain ⟨z,hz⟩:=lo
    obtain ⟨w,hw⟩:=hi
    rw [←sq] at hz hw
    refine ⟨x,y,z,w,xp,?_,t.reduced,by omega,hw⟩
    by_contra! zero
    have zz:z=0:=by omega
    rw [zz] at hz;simp at hz;omega
  · rintro ⟨x,y,z,w,xp,zp,co,hz,hw⟩
    have xq:0<(x:ℚ):=by exact_mod_cast xp
    have zq:0<(z:ℚ):=by exact_mod_cast zp
    have leftq:(z:ℚ)^2+2*b*x^2=y^2:=by exact_mod_cast hz
    have rightq:(y:ℚ)^2+2*b*x^2=w^2:=by exact_mod_cast hw
    have room:0<(b:ℚ)*(x:ℚ)^2:=by positivity
    have wz:(z:ℚ)<w:=by nlinarith [sq_nonneg ((w:ℚ)-z),show 0≤(w:ℚ) by positivity]
    have yp:0<(y:ℚ):=by nlinarith [show 0≤(y:ℚ) by positivity,sq_pos_of_pos zq]
    refine ⟨((w:ℚ)-z)/x,((w:ℚ)+z)/x,2*(y:ℚ)/x,div_pos (sub_pos.mpr wz) xq,by positivity,by positivity,?_,?_⟩
    · field_simp [xq.ne'];nlinarith only [leftq,rightq]
    · field_simp [xq.ne'];linear_combination -leftq-rightq

#print axioms triangle_legs_differ
#print axioms triangle_progression
end PowerfulEuclid.CongruentFilter

