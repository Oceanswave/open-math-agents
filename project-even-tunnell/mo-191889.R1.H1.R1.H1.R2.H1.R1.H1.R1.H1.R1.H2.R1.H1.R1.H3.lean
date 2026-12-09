import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
/-! Use multiplicativity of the actual elliptic Euler product. Polynomial coefficient growth only needs to be verified on positive prime powers. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve

theorem prime_powers_suffice {A:ArithmeticFunction ℤ} (multi:IsMultiplicative A) (k:ℕ)
    (bound:∀p e:ℕ,p.Prime → 0<e → ‖(A (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^k) (n:ℕ):
    ‖(A n:ℂ)‖≤(n:ℝ)^k:=by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e prime pos=>exact bound p e prime pos
  | zero=>simp
  | one=>simp [multi.map_one]
  | coprime a b ha hb ab L R=>
    rw [multi.map_mul_of_coprime ab,Int.cast_mul,norm_mul,Nat.cast_mul,mul_pow]
    exact mul_le_mul L R (norm_nonneg _) (by positivity)

end PowerfulEuclid.CoefficientGrowth
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3:=by
  intro A multi powers
  refine ⟨1,3,by norm_num,?_⟩
  intro n pos
  rw [norm_div,Complex.norm_natCast,one_mul]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast pos : 1≤(n:ℝ))).trans (PowerfulEuclid.CoefficientGrowth.prime_powers_suffice multi 3 powers n)
