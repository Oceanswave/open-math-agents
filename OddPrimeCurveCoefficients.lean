import OddMinimalReduction
import AffineChangeCardinality
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain NumberField PowerSeries

theorem odd_model_point_count (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K] {p:ℕ} [Fact p.Prime]
    (e:IsLocalRing.ResidueField R ≃+* ZMod p) (odd:p≠2):
    Nat.card (((baseCurve K).minimal R).reduction R).toAffine.Point=affineTraceCount p:=by
  let k:=IsLocalRing.ResidueField R
  have ge:=Fact.out (p:=p.Prime) |>.two_le
  have pos:2%p≠0:=by rw [Nat.mod_eq_of_lt (by omega : 2<p)];decide
  have nz:(2:ZMod p)≠0:=by intro zero;have eq:=congrArg ZMod.val zero;simpa [ZMod.val_ofNat,pos] using eq
  have nz':(2:k)≠0:=by intro zero;apply nz;exact (map_ofNat e 2).symm.trans ((congrArg e zero).trans (map_zero e))
  have two:IsUnit (2:R):=(IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simpa [map_ofNat] using nz')
  obtain ⟨D,hd⟩:=odd_minimal_reduction R K two
  letI ell:(baseCurve k).IsElliptic:=(baseCurve k).isElliptic_iff.mpr (by rw [base_delta];exact (isUnit_iff_ne_zero.mpr nz').pow _)
  letI ell':(D • baseCurve k).IsElliptic:=by
    rw [hd];exact (hasGoodReduction_iff_isElliptic_reduction R).mp (base_odd_good R K two).2
  letI target:((baseCurve k).map e.toRingHom).IsElliptic:=by
    rw [base_map];apply (baseCurve (ZMod p)).isElliptic_iff.mpr
    rw [base_delta];exact (isUnit_iff_ne_zero.mpr nz).pow _
  have card:=card_map_ring_equiv e (baseCurve k)
  rw [base_map] at card
  rw [←hd,card_variable_change,card,base_affine_count p odd]

theorem odd_prime_powers (p:ℕ) (hp:p.Prime) (odd:p≠2) (n:ℕ):
    letI : Fact p.Prime:=⟨hp⟩
    (baseCurve ℚ).LFunction (p^n)=recurrence ((p:ℤ)+1-affineTraceCount p) p n:=by
  letI : Fact p.Prime:=⟨hp⟩
  let v:Place:=primeIndex.symm ⟨p,hp⟩
  let R:=v.adicCompletionIntegers ℚ
  let K:=v.adicCompletion ℚ
  have idx:(primeIndex v).val=p:=congrArg Subtype.val (primeIndex.apply_symm_apply ⟨p,hp⟩)
  haveI : Fact (primeIndex v).val.Prime:=⟨(primeIndex v).property⟩
  let E:=Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let e:IsLocalRing.ResidueField R ≃+* ZMod (primeIndex v).val:=
    (IsLocalRing.ResidueField.mapEquiv E.toAlgEquiv.toRingEquiv).trans (PadicInt.residueField (p:=(primeIndex v).val))
  let g:IsLocalRing.ResidueField R ≃+* ZMod p:=e.trans (RingEquiv.cast idx)
  have q:Nat.card (IsLocalRing.ResidueField R)=p:=(residue_order v).trans idx
  have count:=odd_model_point_count R K g odd
  have two:IsUnit (2:R):=by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro zero
    have h:=congrArg (fun x=>ZMod.val (g x)) zero
    have size:2<p:=lt_of_le_of_ne hp.two_le (Ne.symm odd)
    simpa [map_ofNat,ZMod.val_ofNat,Nat.mod_eq_of_lt size] using h
  have good:= (base_odd_good R K two).2
  have eq:=rational_prime_coefficient (baseCurve ℚ) v n
  rw [idx] at eq
  rw [eq]
  change coeff n (((baseCurve ℚ).map (algebraMap ℚ K)).localPowerSeries R)=_
  rw [base_map]
  have poly:((baseCurve K).localPolynomial R:PowerSeries ℤ)=quad ((p:ℤ)+1-affineTraceCount p) p:=by
    unfold localPolynomial;rw [if_pos good]
    simp only [q,count,quad,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow,Polynomial.coe_one]
  rw [localPowerSeries,poly,quad_reciprocal,coeff_mk]

theorem actual_hecke_traces:(baseCurve ℚ).LFunction 3=0 ∧ (baseCurve ℚ).LFunction 5=2:=by
  constructor
  · have h:=odd_prime_powers 3 (by decide) (by decide) 1
    change (baseCurve ℚ).LFunction (3^1)=recurrence _ _ 1 at h
    exact h.trans (by decide +kernel)
  · have h:=odd_prime_powers 5 (by decide) (by decide) 1
    change (baseCurve ℚ).LFunction (5^1)=recurrence _ _ 1 at h
    exact h.trans (by decide +kernel)
#print axioms odd_model_point_count
#print axioms odd_prime_powers
#print axioms actual_hecke_traces
end PowerfulEuclid.CoefficientGrowth
