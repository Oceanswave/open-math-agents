import UniqueSplitTraceCoordinate
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

theorem recurrence_as_gaussian_sum {a q:ℤ} {u v:ℂ} (S:u+v=a) (P:u*v=q) (n:ℕ):
    (recurrence a q n:ℂ)=∑i∈range (n+1),u^i*v^(n-i):=by
  let A:=fun k:ℕ=>(recurrence a q k:ℂ)
  have step (k:ℕ):A (k+1)=u^(k+1)+v*A k:=by
    induction k with
    | zero=>simpa [A,recurrence] using S.symm
    | succ k ih=>
      have E:A (k+2)=(a:ℂ)*A (k+1)-(q:ℂ)*A k:=by simp [A,recurrence]
      rw [E,←S,←P,ih,pow_succ u (k+1)]
      ring
  change A n=_
  induction n with
  | zero=>simp [A,recurrence]
  | succ n ih=>
    rw [step,geom_sum₂_succ_eq u v (n:=n+1),ih]
    simp

theorem curve_split_power_from_squares {p m:ℕ} (hp:p.Prime) {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]) (n:ℕ):
    ((baseCurve ℚ).LFunction (p^n):ℂ)=
      ∑j∈range (n+1),((x:ℂ)+y*I)^j*((x:ℂ)-y*I)^(n-j):=by
  letI : Fact p.Prime:=⟨hp⟩
  rw [powers_arithmetic p hp,tracePower,if_neg (show p≠2 by omega),pair_recurrence]
  apply recurrence_as_gaussian_sum
  · rw [split_trace_from_squares form rep sign];push_cast;ring
  · have H:(p:ℂ)=(x:ℂ)^2+(y:ℂ)^2:=by exact_mod_cast rep
    rw [Int.cast_natCast,H];linear_combination -(y:ℂ)^2*I_sq

#print axioms recurrence_as_gaussian_sum
#print axioms curve_split_power_from_squares
end PowerfulEuclid.CoefficientGrowth
