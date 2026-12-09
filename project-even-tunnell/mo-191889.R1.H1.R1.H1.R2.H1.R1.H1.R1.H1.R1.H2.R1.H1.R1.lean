import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Use multiplicativity of the actual elliptic Euler product. Polynomial coefficient growth only needs to be verified on positive prime powers. Credit: @Oceanswave. -/
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
def H1 : Prop := let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ);let A:=W.LFunction;∀p e:ℕ,p.Prime → 0<e → ‖(A (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^3
def H2 : Prop := ∀W:WeierstrassCurve ℚ,ArithmeticFunction.IsMultiplicative W.LFunction
def H3 : Prop := ∀A:ArithmeticFunction ℤ,ArithmeticFunction.IsMultiplicative A → (∀p e:ℕ,p.Prime → 0<e → ‖(A (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^3) → ∃(C:ℝ) (k:ℕ),0≤C ∧ ∀n:ℕ,0<n → ‖(A n:ℂ)/(n:ℂ)‖≤C*(n:ℝ)^k
theorem main:H1 → H2 → H3 → OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1:=by
  intro powers multi bound
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  exact bound W.LFunction (multi W) powers
end OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
