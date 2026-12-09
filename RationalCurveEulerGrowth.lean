import PrimeIndexedEulerProduct
namespace PowerfulEuclid.CoefficientGrowth
open IsDedekindDomain NumberField ArithmeticFunction WeierstrassCurve

abbrev Place:=HeightOneSpectrum (𝓞 ℚ)
noncomputable abbrev primeIndex:Place≃Nat.Primes:=Rat.HeightOneSpectrum.primesEquiv

theorem residue_order (v:Place):Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))=(primeIndex v).val:=by
  let p:=primeIndex v
  letI:Fact (p.val.Prime):=⟨p.2⟩
  let E:=Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let e:=IsLocalRing.ResidueField.mapEquiv E.toAlgEquiv.toRingEquiv
  let g:=PadicInt.residueField (p:=p.val)
  exact (Nat.card_congr (e.trans g).toEquiv).trans (Nat.card_zmod p.val)

noncomputable abbrev localSeries (W:WeierstrassCurve ℚ) (v:Place):PowerSeries ℤ:=
  (W.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

theorem rational_prime_coefficient (W:WeierstrassCurve ℚ) (v:Place) (e:ℕ):
    W.LFunction ((primeIndex v).val^e)=PowerSeries.coeff e (localSeries W v):=by
  change (eulerProduct (fun w:Place=>ofPowerSeries (Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ))) (localSeries W w))) _=_
  simp_rw [residue_order]
  exact prime_euler_coeff primeIndex (localSeries W) (fun i=>by simp [localSeries,localPowerSeries]) v e

theorem rational_prime_bound (W:WeierstrassCurve ℚ) (p e:ℕ) (hp:p.Prime):
    ‖(W.LFunction (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^3:=by
  let v:Place:=primeIndex.symm ⟨p,hp⟩
  have idx:(primeIndex v).val=p:=congrArg Subtype.val (primeIndex.apply_symm_apply ⟨p,hp⟩)
  have eq:=residue_order v
  rw [idx] at eq
  have size:2≤Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)):=eq ▸ hp.two_le
  have local_:=local_power_bound (v.adicCompletionIntegers ℚ) (W.baseChange (v.adicCompletion ℚ)) size e
  change |PowerSeries.coeff e (localSeries W v)|≤((Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)):ℤ)^e)^3 at local_
  rw [eq] at local_
  have E:=rational_prime_coefficient W v e
  rw [idx] at E
  rw [E,Complex.norm_intCast]
  exact_mod_cast local_

theorem rational_polynomial_growth (W:WeierstrassCurve ℚ) (n:ℕ):‖(W.LFunction n:ℂ)‖≤(n:ℝ)^3:=
  prime_powers_suffice (curve_multiplicative W) 3 (fun p e hp _=>rational_prime_bound W p e hp) n
#print axioms residue_order
#print axioms rational_prime_coefficient
#print axioms rational_prime_bound
#print axioms rational_polynomial_growth
end PowerfulEuclid.CoefficientGrowth

