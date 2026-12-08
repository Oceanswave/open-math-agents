import ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump

/-- Every late block must pass a scalar polynomial sign test at its actual Farey tail. -/
theorem eventual_return_test {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,∀ n:ℕ,
      let w:=digitsMatrix (bit x) m n
      let u:=param (mesh (m+n) (address x (m+n))) x
      0 < u ∧ 0 ≤ ((w.c:ℝ)*u^2+((w.a:ℝ)-w.d)*u-w.b)*((w.a+w.c*u)^2-(2:ℝ)^n):=by
  obtain ⟨T,support⟩:=eventual_support hf unit fx nd peak
  refine ⟨T,?_⟩
  intro m late n
  let s:=mesh m (address x m)
  let t:=mesh (m+n) (address x (m+n))
  let w:=digitsMatrix (bit x) m n
  let z:=param s x
  let u:=param t x
  have act:w.act s=t:=matrix_fits unit.1 m n
  obtain ⟨zp,atX,first⟩:=support m late
  obtain ⟨up,hit,second⟩:=support (m+n) (by omega)
  change 0 < u at up
  change 0 < z at zp
  change ray t u=x at hit
  obtain ⟨_,_,hi⟩:=fixed_interior hf unit fx nd m
  have d:0 < (s.d:ℝ):=by exact_mod_cast positive m (address x m+1)
  have b:0 < s.b:=positive m (address x m)
  change x < (s.c:ℝ)/s.d at hi
  have r:0 < (s.c:ℝ)-s.d*x:=by linarith only [(lt_div_iff₀ d).mp hi]
  have bp:0 < (w.act s).b:=by rw [act];exact positive (m+n) _
  have id:factor w u*z=numer w u:=param_transport up.le bp r (by rwa [act])
  have scale:=matrix_scale (bit x) m n
  change 0 < w.a ∧ w.m=2^n at scale
  have ep:0 < factor w u:=by unfold factor;have a:=scale.1;positivity
  have den:0 < weight s z:=by unfold weight;positivity
  have mp:0 < s.m:=Nat.two_pow_pos m
  change Supports (ordinate f) z (slope s z) at first
  change Supports (ordinate f) u (slope t u) at second
  rw [←act] at second
  have sign:=return_sign zp.le up.le den ep mp id first second
  refine ⟨up,?_⟩
  change 0 ≤ ((w.c:ℝ)*u^2+((w.a:ℝ)-w.d)*u-w.b)*((w.a+w.c*u)^2-(2:ℝ)^n)
  rw [scale.2,Nat.cast_pow,Nat.cast_ofNat] at sign
  dsimp [factor,numer] at sign
  linarith only [sign]

#print axioms eventual_return_test
end MinkowskiSeparation.MixedGrowth.Chords
