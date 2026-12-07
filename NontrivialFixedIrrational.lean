import RationalOrbit
import Mathlib.NumberTheory.Real.Irrational
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820

theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)

theorem left_irrational {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) : Irrational x := by
  rintro ⟨q,rfl⟩
  have qp : (0:ℚ)<q:=by exact_mod_cast hx.1
  have z : 0≤q.num:=(Rat.num_nonneg.mpr qp.le)
  have v : (q:ℝ)=(q.num.toNat:ℝ)/q.den:=by
    have num : (q.num.toNat:ℝ)=(q.num:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg z)
    rw [num,Rat.cast_def]
  have small : q.num.toNat≤q.den:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (div_le_one (by exact_mod_cast q.den_pos : (0:ℝ)<q.den)).mp
    rw [←v]
    linarith [hx.2]
  have im:=question_eq hf q.num.toNat q.den q.den_pos small
  rw [←v,fx] at im
  exact no_left_dyadic hf hx fx _ _ im
#print axioms left_irrational
end MinkowskiLocalSlopes.Mesh.Orbit
