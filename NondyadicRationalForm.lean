import NondyadicSeparation
namespace MinkowskiSeparation.Shadow
open Set OMA.S_oeis_a048820
private theorem nondivides {p q:ℕ} (cop:p.Coprime q) (nd:∀ j:ℕ,q≠2^j) (n:ℕ) :
    ¬q∣2^n*p:=by
  intro dv
  obtain ⟨j,_,eq⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp (cop.symm.dvd_of_dvd_mul_right dv)
  exact nd j eq

theorem all_nondyadic_rationals {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {p q e:ℕ}
    (fit:p < q) (cop:p.Coprime q) (nd:∀ j:ℕ,q≠2^j) (large:q < 2^e) :
    1/((q:ℝ)*2^(e*e)) ≤ |f ((p:ℝ)/q)-(p:ℝ)/q| :=
  rational_displacement hf (by omega) fit large (nondivides cop nd)

theorem all_fixed_points {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (fixed:f x=x) {p q e:ℕ} (fit:p < q) (cop:p.Coprime q) (nd:∀ j:ℕ,q≠2^j)
    (large:q < 2^e) (four:4≤e) :
    1/((q:ℝ)*2^(e*e)) ≤ |x-(p:ℝ)/q| :=
  fixed_separation hf hx fixed (by omega) fit large four (nondivides cop nd)
#print axioms all_nondyadic_rationals
#print axioms all_fixed_points
end MinkowskiSeparation.Shadow

