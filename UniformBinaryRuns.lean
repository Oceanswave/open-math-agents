import UniformHeightGrowth
open private MinkowskiSeparation.MixedGrowth.near_edge from DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

theorem constant_near_dyadic {x:ℝ} (xp:0≤x) {a t:ℕ} {dir:Bool} (d:∀ j<t,bit x (a+j)=dir):
    ∃ i:ℕ,|x-(i:ℝ)/2^a|≤1/(2:ℝ)^(a+t):=by
  let i:=sideIndex (address x a) dir
  have word:=constant_word xp dir a t d
  change sideIndex (address x (a+t)) dir=2^t*i at word
  have near:=MinkowskiSeparation.MixedGrowth.near_edge xp (a+t) dir
  rw [word,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) a t] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel,←pow_add] at near
  exact ⟨i,near⟩

theorem sublinear_excess_mixing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (a:ℕ):
    Mixed (bit x) a (2*a+2*a.sqrt+9):=by
  let k:=a.sqrt+2
  have scale:a<k*(k-1):=by
    have s:=Nat.lt_succ_sqrt' a
    dsimp [k]
    nlinarith only [s]
  let t:=a+2*a.sqrt+9
  have last:a+t=2*a+2*a.sqrt+9:=by dsimp [t];omega
  intro dir
  by_contra! absent
  have d:∀ j<t,bit x (a+j)=(!dir):=by
    intro j hj
    have ne:=absent (a+j) (by omega) (by omega)
    cases dir <;> simpa using ne
  obtain ⟨i,near⟩:=constant_near_dyadic half.1.le d
  have e:=quadratic_log_separation hf half fx finite k i (2^a) (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) scale)
  push_cast at e
  have positive:0<(2:ℝ)^(a+t):=by positivity
  have bound:= (le_div_iff₀ positive).mp near
  have same:(2:ℝ)^(a+t)=32*4^k*((2:ℝ)^a)^2:=by
    rw [show a+t=a*2+(2*k+5) by dsimp [t,k];omega,pow_add,pow_mul,pow_add,pow_mul];norm_num;ring
  rw [same] at bound
  have h:0 < |x-(i:ℝ)/2^a|:=abs_pos.mpr (sub_ne_zero.mpr (Orbit.no_left_dyadic hf half fx a i))
  have m:0<((2:ℝ)^a)^2 * |x-(i:ℝ)/2^a|:=by positivity
  have le:1≤(4:ℝ)^k:=one_le_pow₀ (by norm_num)
  nlinarith only [e,bound,m,mul_nonneg (sub_nonneg.mpr le) m.le]

#print axioms sublinear_excess_mixing
end MinkowskiSeparation.MixedGrowth

