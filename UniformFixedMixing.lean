import UniformFixedGap
open private MinkowskiSeparation.MixedGrowth.near_edge from DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection Set

theorem fixed_mixed_block {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (a:ℕ):
    Mixed (bit x) a (3*a+4):=by
  intro dir
  by_contra! absent
  let t:=2*a+4
  have eq:a+t=3*a+4:=by dsimp [t];omega
  have digit:∀ j<t,bit x (a+j)=(!dir):=by
    intro j hj
    have ne:=absent (a+j) (by omega) (by omega)
    cases dir <;> simpa using ne
  let i:=sideIndex (address x a) (!dir)
  have word:=constant_word half.1.le (!dir) a t digit
  change sideIndex (address x (a+t)) (!dir)=2^t*i at word
  have near:=MinkowskiSeparation.MixedGrowth.near_edge half.1.le (a+t) (!dir)
  rw [word,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ) a t] at near
  have cancel:(2:ℝ)^t*i/(2^a*2^t)=(i:ℝ)/2^a:=by field_simp
  rw [cancel,←pow_add,eq] at near
  have low:=uniform_cubic_gap hf half fx finite i (2^a) (Nat.two_pow_pos _)
  push_cast at low
  have scale:(2:ℝ)^(3*a+4)=16*((2:ℝ)^a)^3:=by rw [pow_add,Nat.mul_comm 3 a,pow_mul];ring
  rw [scale] at near
  have pos:0<((2:ℝ)^a)^3:=by positivity
  exact (not_lt_of_ge (low.trans near)) (one_div_lt_one_div_of_lt (by positivity) (by linarith only [pos]))

theorem uniform_mixing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (a:ℕ) (ap:0<a):Mixed (bit x) a (7*a):=by
  intro dir
  obtain ⟨j,lo,hi,val⟩:=fixed_mixed_block hf half fx finite a dir
  exact ⟨j,lo,by omega,val⟩

theorem uniform_inverse_height {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (finite:¬Liouville x) (k t p q:ℕ) (tp:0<t) (qp:0<q) (qt:q<t^k):
    1≤((21^k*t:ℕ)+1:ℝ)*q^2*|x-(p:ℝ)/q|:=by
  let n:=21^k*t
  have A:=arbitrary_power (K:=7) (by decide) (uniform_mixing hf half fx finite) k t tp
  have h:q<height (bit x) n:=qt.trans_le A
  have unit:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have nd:Nondyadic (f x):=by rw [fx];exact fun m j=>Orbit.no_left_dyadic hf half fx m j
  obtain ⟨sz,pos⟩:=located_address hf unit (by rw [fx];exact half.1.le) nd n
  rw [fx] at sz pos
  unfold height at h
  rw [pair_address half.1.le (by linarith [half.2])] at h
  exact height_separates sz qp h pos

#print axioms fixed_mixed_block
#print axioms uniform_inverse_height
end MinkowskiSeparation.MixedGrowth

