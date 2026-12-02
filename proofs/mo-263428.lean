import OMAStatements.S_mo_263428
import Mathlib

-- Credit: @Oceanswave

/-!
Stirling's formula for the factorial: `n! / (√(2n) · (n / e)^n) → √π` as `n → ∞`, directly from
`Stirling.tendsto_stirlingSeq_sqrt_pi`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263428.main :=
  Stirling.tendsto_stirlingSeq_sqrt_pi
