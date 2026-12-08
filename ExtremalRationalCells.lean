import InteriorExtremalBudgets
import ExtremalFibonacciSeparation
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords.BirthFan

def clearsRational (n i p q:ℕ):Prop:=
  let M:=2^n
  let k:=(fibonacciAge q+4)*q
  M+k*(i*q)≤k*(M*p) ∨ M+k*(M*p)≤k*((i+1)*q)

theorem separated_cell {x:ℝ} (xp:0≤x) (sep:Separated x) {p q:ℕ}
    (pp:0<p) (pq:p<q) (co:p.Coprime q) (win:5*q<12*p ∧ 7*p<3*q) (n:ℕ):
    clearsRational n (address x n) p q:=by
  let i:=address x n
  let t:=fibonacciAge q+4
  have qp:0<(q:ℝ):=by exact_mod_cast pp.trans pq
  have mpos:0<(2:ℝ)^n:=by positivity
  have lo:5*(q:ℝ)<12*p:=by exact_mod_cast win.1
  have hi:7*(p:ℝ)<3*q:=by exact_mod_cast win.2
  have w:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7):=⟨(lt_div_iff₀ qp).mpr (by linarith only [lo]),(div_lt_iff₀ qp).mpr (by linarith only [hi])⟩
  have info:=sep p q pp pq co w
  have realt:(t:ℝ)=(fibonacciAge q:ℝ)+4:=by dsimp[t];push_cast;rfl
  rw [←realt] at info
  obtain ⟨L,R⟩:=cell_address xp n
  change (i:ℝ)≤2^n*x at L
  change (2:ℝ)^n*x<(i:ℝ)+1 at R
  have cancel:((p:ℝ)/q)*q=p:=div_mul_cancel₀ _ qp.ne'
  have fL:=mul_le_mul_of_nonneg_right L (show 0≤(t:ℝ)*q^2 by positivity)
  have fR:=mul_le_mul_of_nonneg_right R.le (show 0≤(t:ℝ)*q^2 by positivity)
  have eq:((p:ℝ)/q)*((t:ℝ)*q^2)*2^n=(t:ℝ)*q*p*2^n:=by field_simp
  by_cases h:x≤(p:ℝ)/q
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at info
    have A:=mul_le_mul_of_nonneg_right info mpos.le
    have C:(2:ℝ)^n+(t*q:ℝ)*(i*q)≤(t*q:ℝ)*(2^n*p):=by nlinarith only [A,eq,fL]
    left
    exact_mod_cast C
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at info
    have A:=mul_le_mul_of_nonneg_right info mpos.le
    have C:(2:ℝ)^n+(t*q:ℝ)*(2^n*p)≤(t*q:ℝ)*(((i:ℝ)+1)*q):=by nlinarith only [A,eq,fR]
    right
    exact_mod_cast C

theorem separated_on_side {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x):Separated x:=by
  obtain ⟨l,u,hl,hu,fl,fu,sl,su,bounds⟩:=extrema_fibonacci_separation hf
  obtain ⟨lx,xu⟩:=bounds x ⟨win.1.le,win.2.le⟩ fx
  rcases side with left|right
  · obtain lt|eq:=lt_or_eq_of_le lx
    · exact (not_lt_of_ge fl.ge (left l ⟨hl.1,lt⟩)).elim
    · exact eq ▸ sl
  · obtain lt|eq:=lt_or_eq_of_le xu
    · exact (not_lt_of_ge fu.le (right u ⟨lt,hu.2⟩)).elim
    · exact eq.symm ▸ su

#print axioms separated_cell
#print axioms separated_on_side
end MinkowskiSeparation.MixedGrowth

