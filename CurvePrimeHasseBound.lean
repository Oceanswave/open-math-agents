import SplitPrimeJacobiTrace
namespace PowerfulEuclid.CoefficientGrowth
open Complex

theorem arithmetic_hasse (p:ℕ) (hp:p.Prime) (odd:p≠2):‖(arithmeticTrace p:ℂ)‖≤2*Real.sqrt p:=by
  letI : Fact p.Prime:=⟨hp⟩
  have residues:p%4=1 ∨ p%4=3:=by
    have h:=hp.odd_of_ne_two odd
    obtain ⟨k,e⟩:=h;omega
  rcases residues with split|inert
  · let eta:=legendreC (ZMod p)
    obtain ⟨χ,O,sq⟩:=quartic_sqrt p split
    change χ^2=eta at sq
    have char_ne:ringChar ℂ≠ringChar (ZMod p):=by rw [ringChar.eq_zero,ZMod.ringChar_zmod_n];exact hp.ne_zero.symm
    have non (k:ℕ) (small:0<k) (less:k<4):χ^k≠1:=by
      intro e
      have divides:=orderOf_dvd_of_pow_eq_one e
      rw [O] at divides
      exact (Nat.le_of_dvd small divides).not_gt less
    have X:χ≠1:=by simpa using non 1 (by decide) (by decide)
    have Y:eta≠1:=sq ▸ non 2 (by decide) (by decide)
    have cube:χ*eta=χ^3:=by rw [←sq];group
    have fourth:χ^4=1:=O ▸ pow_orderOf_eq_one χ
    have fifth:χ*eta*eta=χ:=by rw [←sq,show χ*χ^2*χ^2=χ^4*χ by group,fourth,one_mul]
    have XY:χ*eta≠1:=cube ▸ non 3 (by decide) (by decide)
    have A:=jacobi_absolute char_ne χ eta X Y XY
    have B:=jacobi_absolute char_ne (χ*eta) eta XY Y (by rw [fifth];exact X)
    have unit:‖eta (-8)‖≤1:=by
      rcases ((quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)) (-8) with h|h|h <;>
        change eta (-8)=_ at h <;> rw [h] <;> norm_num
    rw [split_jacobi_trace p odd χ sq, norm_mul,norm_neg]
    change ‖eta (-8)‖*‖jacobiSum χ eta+jacobiSum (χ*eta) eta‖≤_
    calc
      _ ≤ 1*(‖jacobiSum χ eta‖+‖jacobiSum (χ*eta) eta‖):=mul_le_mul unit (norm_add_le ..) (norm_nonneg _) zero_le_one
      _ = _:=by rw [A,B,ZMod.card];ring
  · rw [arithmetic_character p odd]
    simp only [legendreC_value,←Int.cast_sum,inert_character_sum p inert,Int.cast_zero,neg_zero,norm_zero]
    positivity

theorem curve_prime_hasse (p:ℕ) (hp:p.Prime):‖((baseCurve ℚ).LFunction p:ℂ)‖≤2*Real.sqrt p:=by
  by_cases even:p=2
  · subst p;rw [even_coefficients_zero (dvd_refl 2),Int.cast_zero,norm_zero];positivity
  have eq:=powers_arithmetic p hp 1
  simp [tracePower,even] at eq
  rw [eq]
  exact arithmetic_hasse p hp even
#print axioms arithmetic_hasse
#print axioms curve_prime_hasse
end PowerfulEuclid.CoefficientGrowth
