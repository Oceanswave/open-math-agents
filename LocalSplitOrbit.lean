import AlignedSplitOrbit
import RealFareyConjugacy
import RationalOrbit
namespace MinkowskiSeparation.MixedGrowth.LocalSplit
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def localValue (s:Box) (u v:ℕ):ℕ×ℕ:=
  let h:=Orbit.question v (u+v)
  (s.j*2^h.2+h.1,s.m*2^h.2)

def coordinates (s:Box) (p q:ℕ):ℕ×ℕ:=(s.c*q-p*s.d,s.b*p-s.a*q)
def insideCell (s:Box) (p q:ℕ):Prop:=s.a*q ≤ s.b*p ∧ p*s.d ≤ s.c*q
instance (s:Box) (p q:ℕ):Decidable (insideCell s p q):=by unfold insideCell;infer_instance

theorem reconstruct {s:Box} (det:s.b*s.c=s.a*s.d+1) {p q:ℕ} (h:insideCell s p q):
    let t:=coordinates s p q
    s.a*t.1+s.c*t.2=p ∧ s.b*t.1+s.d*t.2=q:=by
  obtain ⟨lo,hi⟩:=h
  let u:=s.c*q-p*s.d
  let v:=s.b*p-s.a*q
  have U:u+p*s.d=s.c*q:=Nat.sub_add_cancel hi
  have V:v+s.a*q=s.b*p:=Nat.sub_add_cancel lo
  change s.a*u+s.c*v=p ∧ s.b*u+s.d*v=q
  exact ⟨by nlinarith only [congrArg (·*p) det,congrArg (s.a*·) U,congrArg (s.c*·) V],
    by nlinarith only [congrArg (·*q) det,congrArg (s.b*·) U,congrArg (s.d*·) V]⟩

theorem local_value {n i u v:ℕ} (fit:i<2^n) (nonzero:0<u+v)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let s:=mesh n i;let w:=localValue s u v
    f (Chart.frac s u v)=(w.1:ℝ)/w.2:=by
  let s:=mesh n i
  let h:=Orbit.question v (u+v)
  have chart:=Chart.mesh_conjugacy n i fit f hf (u:ℝ) (v:ℝ) (by positivity) (by positivity) (by exact_mod_cast nonzero)
  have sym:=Orbit.question_eq hf v (u+v) nonzero (by omega)
  change f ((v:ℝ)/(u+v:ℕ))=(h.1:ℝ)/2^h.2 at sym
  rw [Nat.cast_add] at sym
  rw [sym] at chart
  change (s.m:ℝ)*f (Chart.frac s u v)=s.j+(h.1:ℝ)/2^h.2 at chart
  change f (Chart.frac s u v)=((s.j*2^h.2+h.1:ℕ):ℝ)/(s.m*2^h.2:ℕ)
  push_cast
  have m:0<(s.m:ℝ):=by change 0<((2^n:ℕ):ℝ);positivity
  apply (eq_div_iff (mul_ne_zero m.ne' (by positivity))).mpr
  field_simp at chart
  linear_combination chart

def advance (s:Box) (p q:ℕ):ℕ×ℕ:=
  let t:=coordinates s p q
  localValue s t.1 t.2

theorem advance_correct {n i p q:ℕ} (fit:i<2^n) (qp:0<q) (h:insideCell (mesh n i) p q)
    {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let w:=advance (mesh n i) p q
    0<w.2 ∧ f ((p:ℝ)/q)=(w.1:ℝ)/w.2:=by
  let s:=mesh n i
  let t:=coordinates s p q
  have det:s.b*s.c=s.a*s.d+1:=oriented n i fit
  obtain ⟨P,Q⟩:=reconstruct det h
  change s.a*t.1+s.c*t.2=p at P
  change s.b*t.1+s.d*t.2=q at Q
  have nz:0<t.1+t.2:=by
    by_contra! z
    have A:t.1=0:=by omega
    have B:t.2=0:=by omega
    rw [A,B] at Q
    simp only [mul_zero,add_zero] at Q
    omega
  have frac:Chart.frac s t.1 t.2=(p:ℝ)/q:=by
    unfold Chart.frac
    rw [←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,P,←Nat.cast_mul,←Nat.cast_mul,←Nat.cast_add,Q]
  have E:=local_value fit nz hf
  change f (Chart.frac s t.1 t.2)=_ at E
  rw [frac] at E
  refine ⟨?_,E⟩
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)

#print axioms reconstruct
#print axioms local_value
#print axioms advance_correct
end MinkowskiSeparation.MixedGrowth.LocalSplit

