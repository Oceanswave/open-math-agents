import TwoAdicInvariantObstruction
import TwoSquareCoefficientSupport
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain NumberField PowerSeries ArithmeticFunction

theorem local_at_two (v:Place) (idx:(primeIndex v).val=2):
    localSeries (baseCurve ℚ) v=1:=by
  let R:=v.adicCompletionIntegers ℚ
  let K:=v.adicCompletion ℚ
  let p:=(primeIndex v).val
  haveI : Fact p.Prime:=⟨(primeIndex v).property⟩
  let E:=Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let res:=PadicInt.toZModPow (p:=p) 4
  have eq:p^4=16:=by dsimp [p];rw [idx];decide
  let g:R →+* ZMod 16:=(ZMod.ringEquivCongr eq).toRingHom.comp (res.comp E.toAlgEquiv.toRingHom)
  have bad:=two_adic_additive R K g
  have non:=bad.not_hasMultiplicativeReduction
  have ns:¬((baseCurve K).minimal R).HasSplitMultiplicativeReduction R:=fun s=>non s.toHasMultiplicativeReduction
  have poly:(baseCurve K).localPolynomial R=1:=by
    unfold localPolynomial
    rw [if_neg bad.not_hasGoodReduction,if_neg ns,if_neg non]
  change (((baseCurve ℚ).map (algebraMap ℚ K)).localPowerSeries R)=_
  rw [base_map,localPowerSeries,poly,Polynomial.coe_one]
  simpa only [one_mul] using (PowerSeries.mul_invOfUnit (1:PowerSeries ℤ) 1 (by simp))

theorem two_powers_zero (n:ℕ) (positive:0<n):(baseCurve ℚ).LFunction (2^n)=0:=by
  let v:Place:=primeIndex.symm ⟨2,Nat.prime_two⟩
  have idx:(primeIndex v).val=2:=congrArg Subtype.val (primeIndex.apply_symm_apply ⟨2,Nat.prime_two⟩)
  have h:=rational_prime_coefficient (baseCurve ℚ) v n
  rw [idx,local_at_two v idx,coeff_one,if_neg positive.ne'] at h
  exact h

theorem even_coefficients_zero {n:ℕ} (even:2∣n):(baseCurve ℚ).LFunction n=0:=by
  by_cases z:n=0
  · simp [z]
  have p:=Nat.prime_two.factorization_pos_of_dvd z even
  rw [IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) z]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr p.ne') (two_powers_zero _ p)

theorem nonzero_odd_norm {n:ℕ} (hit:(baseCurve ℚ).LFunction n≠0):
    Odd n ∧ ∃x y:ℕ,n=x^2+y^2:=by
  exact ⟨Nat.not_even_iff_odd.mp (fun ev=>hit (even_coefficients_zero (even_iff_two_dvd.mp ev))),curve_coefficient_support hit⟩
#print axioms local_at_two
#print axioms two_powers_zero
#print axioms even_coefficients_zero
#print axioms nonzero_odd_norm
end PowerfulEuclid.CoefficientGrowth
