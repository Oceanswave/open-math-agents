import RepellingRationalBound
import FixedExponentDichotomy
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Filter Set
open scoped Topology

theorem nonliouville_of_cubic {x:ℝ} (xp:0<x)
    (bound:∃ Q:ℕ,∀ p q:ℕ,Q≤q → p.Coprime q → 1/(4*(q:ℝ)^3)≤|x-(p:ℝ)/q|):¬Liouville x:=by
  intro liou
  obtain ⟨Q,gap⟩:=bound
  obtain ⟨δ,dp,avoid⟩:=Metric.mem_nhds_iff.mp (liou.irrational.eventually_forall_le_dist_cast_rat_of_den_le Q)
  have ball:(δ/2)∈Metric.ball (0:ℝ) δ:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<δ/2)];linarith
  have finiteGap:∀ r:ℚ,r.den≤Q → δ/2≤|x-(r:ℝ)|:=avoid ball
  let η:=min (δ/2) x
  have ep:0<η:=lt_min (by linarith) xp
  obtain ⟨N,rem⟩:=exists_nat_gt (1/η)
  obtain ⟨b,size,a,_,close⟩:=((eventually_gt_atTop (N+4)).and_frequently (liou.frequently_exists_num 4)).exists
  have bp:0<b:=by omega
  have br:0<(b:ℝ):=by exact_mod_cast bp
  have four:(4:ℝ)<b:=by exact_mod_cast (show 4<b by omega)
  have inv:1/(b:ℝ)<η:=by
    apply (div_lt_iff₀ br).mpr
    have z:= (div_lt_iff₀ ep).mp rem
    have m:(N:ℝ)≤b:=by exact_mod_cast (show N≤b by omega)
    nlinarith only [z,mul_le_mul_of_nonneg_right m ep.le]
  have b4:b≤b^4:=Nat.le_self_pow (by decide) _
  have tiny:1/(b:ℝ)^4<η:=(one_div_le_one_div_of_le br (by exact_mod_cast b4)).trans_lt inv
  let r:=Rat.divInt a b
  have val:(r:ℝ)=(a:ℝ)/b:=by dsimp only [r];rw [Rat.cast_divInt];norm_cast
  rw [←val] at close
  have good:=close.trans tiny
  have big:Q≤r.den:=by
    by_contra! small
    exact (not_lt_of_ge (finiteGap r small.le)) (good.trans_le (min_le_left ..))
  have pos:0<(r:ℝ):=by
    have d:= (abs_lt.mp (good.trans_le (min_le_right ..))).2
    linarith
  have rp:r.num≥0:=Rat.num_nonneg.mpr (by exact_mod_cast pos.le)
  have rv:(r:ℝ)=(r.num.natAbs:ℝ)/r.den:=by
    rw [Rat.cast_def]
    have castAbs (v:ℤ) (pos:0≤v):(v.natAbs:ℝ)=(v:ℝ):=by cases v <;> simp_all
    rw [castAbs r.num rp]
  have bound_:=gap r.num.natAbs r.den big r.reduced
  rw [←rv] at bound_
  have den:r.den≤b:=by
    have z:((Rat.divInt a b).den:ℤ)≤(b:ℤ):=Int.le_of_dvd (by exact_mod_cast bp) (Rat.den_dvd ..)
    exact_mod_cast z
  have cap:(4:ℝ)*(r.den:ℝ)^3≤(b:ℝ)^4:=by
    have pow:(r.den:ℝ)^3≤(b:ℝ)^3:=by exact_mod_cast Nat.pow_le_pow_left den 3
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left pow (by norm_num : (0:ℝ)≤4),mul_le_mul_of_nonneg_right four.le (pow_nonneg br.le 3)]
  exact (not_lt_of_ge bound_) (close.trans_le (one_div_le_one_div_of_le (by positivity) cap))

theorem exponent_left {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x a:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (ax:a<x) (repl:∀ v:ℝ,a<v → v<x → f v≤v):ExponentAtMostTwo x:=by
  rcases fixed_dichotomy hf half fx with li|⟨_,two⟩
  · exact (nonliouville_of_cubic half.1 (repelling_cubic hf half fx ax repl) (dyadic_liouville li)).elim
  · exact two

#print axioms nonliouville_of_cubic
#print axioms exponent_left
end MinkowskiSeparation.MixedGrowth

