import OMAStatements.S_mo_105002
import Mathlib

-- Credit: @Oceanswave

/-!
# Hilbert's Nullstellensatz

Over an algebraically closed field `k`, the vanishing ideal of the zero locus of an ideal
`I` in `MvPolynomial (Fin n) k` equals the radical of `I`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_105002.main := by
  intro _ _ _ _ I
  exact MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
