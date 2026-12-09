import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Reduce ordinary quadratic twist convergence to coefficients obtained by counting points modulo primes and applying integral Euler recurrences. Credit: @Oceanswave. -/
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve

theorem local_multiplicative (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K):
    IsMultiplicative (W.localEulerFactor R):=by
  let q:=Nat.card (IsLocalRing.ResidueField R)
  let P:=W.localPowerSeries R
  have h:P.constantCoeff=1:=by simp [P,localPowerSeries]
  change IsMultiplicative (ofPowerSeries q P)
  by_cases big:1<q
  · letI:Finite (IsLocalRing.ResidueField R):=Nat.finite_of_card_ne_zero (by change q≠0;omega)
    letI:=Fintype.ofFinite (IsLocalRing.ResidueField R)
    have prime:IsPrimePow q:=by simpa [q,Nat.card_eq_fintype_card] using FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact isMultiplicative_ofPowerSeries_of_isPrimePow q prime P h
  · have eq:ofPowerSeries q P=1:=by
      ext n
      simp [ofPowerSeries,big,h]
    rw [eq];exact isMultiplicative_one

theorem curve_multiplicative {K:Type*} [Field K] [NumberField K] (W:WeierstrassCurve K):
    IsMultiplicative W.LFunction:=by
  apply isMultiplicative_eulerProduct
  intro place
  exact local_multiplicative _ _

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

theorem normalized_bound {K:Type*} [Field K] [NumberField K] (W:WeierstrassCurve K) (k:ℕ)
    (bound:∀p e:ℕ,p.Prime → 0<e → ‖(W.LFunction (p^e):ℂ)‖≤((p^e:ℕ):ℝ)^k):
    ∀n:ℕ,0<n → ‖(W.LFunction n:ℂ)/(n:ℂ)‖≤(n:ℝ)^k:=by
  intro n hn
  rw [norm_div,Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast hn : 1≤(n:ℝ))).trans (prime_powers_suffice (curve_multiplicative W) k bound n)
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open PowerSeries

def recurrence (a b:ℤ):ℕ→ℤ
  | 0=>1
  | 1=>a
  | k+2=>a*recurrence a b (k+1)-b*recurrence a b k

noncomputable def quad (a b:ℤ):PowerSeries ℤ:=1-C a*X+C b*X^2

theorem quad_reciprocal (a b:ℤ):
    PowerSeries.invOfUnit (quad a b) 1=PowerSeries.mk (recurrence a b):=by
  let F:=PowerSeries.mk (recurrence a b)
  have prod:quad a b*F=1:=by
    have alg:quad a b*F=F-C a*(F*X^1)+C b*(F*X^2):=by unfold quad;ring
    rw [alg]
    ext n
    simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk,coeff_one]
    match n with
    | 0=>simp [recurrence]
    | 1=>simp [recurrence]
    | k+2=>simp [recurrence]
  have one:constantCoeff (quad a b)=1:=by simp [quad]
  have inv:=PowerSeries.mul_invOfUnit (quad a b) 1 one
  change _=F
  calc
    _ = (quad a b*F)*PowerSeries.invOfUnit (quad a b) 1:=by rw [prod,one_mul]
    _ = F*(quad a b*PowerSeries.invOfUnit (quad a b) 1):=by ring
    _ = F:=by rw [inv,mul_one]

theorem recurrence_bound {q a b:ℤ} (Q:2≤q) (A:|a|≤q^2) (B:|b|≤q) (n:ℕ):
    |recurrence a b n|≤(q^3)^n:=by
  have P:1≤q^3:=by nlinarith [sq_nonneg (q-2),mul_nonneg (by linarith : 0≤q-2) (sq_nonneg q)]
  have gain:q^2+q≤q^3:=by nlinarith [mul_nonneg (by linarith : 0≤q-2) (sq_nonneg q),sq_nonneg (q-1)]
  induction n using Nat.twoStepInduction with
  | zero=>simp [recurrence]
  | one=>simp only [recurrence,pow_one];linarith only [A,gain,Q]
  | more n h₀ h₁=>
    have inc:(q^3)^n≤(q^3)^(n+1):=pow_le_pow_right₀ P (by omega)
    calc
      |recurrence a b (n+2)| ≤ |a*recurrence a b (n+1)|+|b*recurrence a b n|:=abs_sub _ _
      _ ≤ q^2*(q^3)^(n+1)+q*(q^3)^(n+1):=by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul A h₁ (abs_nonneg _) (sq_nonneg _)) (mul_le_mul B (h₀.trans inc) (abs_nonneg _) (by omega))
      _ = (q^2+q)*(q^3)^(n+1):=by ring
      _ ≤ q^3*(q^3)^(n+1):=mul_le_mul_of_nonneg_right gain (pow_nonneg (by omega) _)
      _ = (q^3)^(n+2):=by ring

theorem quad_coeff_bound {q a b:ℤ} (Q:2≤q) (A:|a|≤q^2) (B:|b|≤q) (n:ℕ):
    |coeff n (PowerSeries.invOfUnit (quad a b) 1)|≤(q^n)^3:=by
  rw [quad_reciprocal,coeff_mk,←pow_mul, mul_comm n 3,pow_mul]
  exact recurrence_bound Q A B n
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

theorem affine_card_le {F:Type*} [Field F] [Finite F] (W:WeierstrassCurve F):
    Nat.card W.toAffine.Point≤(Nat.card F)^2+1:=by
  let f:W.toAffine.Point→Option (F×F)
    | .zero=>none
    | .some x y _=>some (x,y)
  have inj:Function.Injective f:=by
    intro P Q h
    cases P <;> cases Q <;> simp_all [f]
  have H:=Nat.card_le_card_of_injective f inj
  letI:=Fintype.ofFinite F
  simpa [Nat.card_eq_fintype_card,pow_two] using H

theorem local_quadratic (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K)
    (big:2≤Nat.card (IsLocalRing.ResidueField R)):
    let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
    ∃a b:ℤ,|a|≤q^2 ∧ |b|≤q ∧ (W.localPolynomial R:PowerSeries ℤ)=quad a b:=by
  let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
  let S:=(W.minimal R).reduction R
  let A:ℤ:=q+1-Nat.card S.toAffine.Point
  have Q:2≤q:=by dsimp only [q];exact_mod_cast big
  letI:Finite (IsLocalRing.ResidueField R):=Nat.finite_of_card_ne_zero (by omega)
  have hi:(Nat.card S.toAffine.Point:ℤ)≤q^2+1:=by dsimp only [q];exact_mod_cast affine_card_le S
  have low:0≤(Nat.card S.toAffine.Point:ℤ):=by positivity
  have aBound:|A|≤q^2:=by
    rw [abs_le]
    dsimp only [A]
    constructor <;> nlinarith only [Q,hi,low,sq_nonneg (q-1)]
  dsimp only
  unfold localPolynomial
  split
  · refine ⟨A,q,aBound,abs_of_nonneg (by omega) |>.le,?_⟩
    change (((1-Polynomial.C A*Polynomial.X+Polynomial.C q*Polynomial.X^2 : Polynomial ℤ):PowerSeries ℤ))=quad A q
    simp only [quad,Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,Polynomial.coe_pow,Polynomial.coe_one]
  · split
    · refine ⟨1,0,?_,by rw [abs_zero];exact (by omega : (0:ℤ)≤q),?_⟩
      · norm_num;nlinarith [sq_nonneg (q-1)]
      · simp [quad]
    · split
      · refine ⟨-1,0,?_,by rw [abs_zero];exact (by omega : (0:ℤ)≤q),?_⟩
        · norm_num;nlinarith [sq_nonneg (q-1)]
        · simp [quad]
      · exact ⟨0,0,by simp [sq_nonneg],by simpa using Q.trans' (by decide : (0:ℤ)≤2),by simp [quad]⟩

theorem local_power_bound (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W:WeierstrassCurve K)
    (big:2≤Nat.card (IsLocalRing.ResidueField R)) (e:ℕ):
    let q:ℤ:=Nat.card (IsLocalRing.ResidueField R)
    |PowerSeries.coeff e (W.localPowerSeries R)|≤(q^e)^3:=by
  obtain ⟨a,b,A,B,eq⟩:=local_quadratic R W big
  unfold localPowerSeries
  rw [eq]
  exact quad_coeff_bound (by exact_mod_cast big) A B e
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction Filter Finset

private theorem product_congr_divisors {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (F G:ι→ArithmeticFunction ℤ) (n:ℕ)
    (agree:∀i∈s,∀d:ℕ,d∣n → F i d=G i d):(∏i∈s,F i) n=(∏i∈s,G i) n:=by
  induction s using Finset.induction_on generalizing n with
  | empty=>simp
  | @insert i s outside ih=>
    rw [prod_insert outside,prod_insert outside,mul_apply,mul_apply]
    apply sum_congr rfl
    intro pair mem
    obtain ⟨prod,_⟩:=Nat.mem_divisorsAntidiagonal.mp mem
    have left:pair.1∣n:=⟨pair.2,prod.symm⟩
    have right:pair.2∣n:=⟨pair.1,by rw [←prod,mul_comm]⟩
    rw [agree i (mem_insert_self ..) _ left,ih _ (fun j hj d hd=>agree j (mem_insert_of_mem hj) d (hd.trans right))]

theorem prime_euler_coeff {ι:Type*} (index:ι≃Nat.Primes) (F:ι→PowerSeries ℤ)
    (constant:∀i,(F i).constantCoeff=1) (v:ι) (e:ℕ):
    (eulerProduct (fun i=>ofPowerSeries (index i).val (F i))) ((index v).val^e)=(F v).coeff e:=by
  classical
  let q:ι→ℕ:=fun i=>(index i).val
  have inject:Function.Injective q:=Subtype.val_injective.comp index.injective
  letI:Northcott q:=⟨fun b=>(Set.finite_Iic b).preimage inject.injOn⟩
  let A:=fun i=>ofPowerSeries (q i) (F i)
  let G:=fun i=>if i=v then A v else (1:ArithmeticFunction ℤ)
  have eqs:=tendsTo_eulerProduct_ofPowerSeries q F constant (q v^e)
  have both:∀ᶠ s:Finset ι in atTop,v∈s ∧ (∏i∈s,A i) (q v^e)=eulerProduct A (q v^e):=by
    filter_upwards [eventually_ge_atTop ({v}:Finset ι),eqs] with s hs eq
    exact ⟨hs (mem_singleton_self v),eq⟩
  obtain ⟨s,mem,at_s⟩:=both.exists
  have same: (∏i∈s,A i) (q v^e)=(∏i∈s,G i) (q v^e):=by
    apply product_congr_divisors
    intro i _ d hd
    by_cases iv:i=v
    · subst i;simp only [G,if_pos rfl]
    rw [show G i=1 by simp [G,iv]]
    by_cases one:d=1
    · subst d;simp [A,constant]
    have N:¬∃k,q i^k=d:=by
      rintro ⟨k,rfl⟩
      have pos:k≠0:=by rintro rfl;exact one (pow_zero _)
      have divides:q i∣q v^e:=(dvd_pow_self _ pos).trans hd
      exact iv (inject ((Nat.prime_dvd_prime_iff_eq (index i).2 (index v).2).mp ((index i).2.dvd_of_dvd_pow divides)))
    change ofPowerSeries (q i) (F i) d=(1:ArithmeticFunction ℤ) d
    rw [ofPowerSeries_apply (index i).2.one_lt,Function.extend_apply' _ _ _ N,Pi.zero_apply,one_apply_ne one]
  have prod:(∏i∈s,G i)=A v:=by simp [G,mem]
  change eulerProduct A (q v^e)=_
  rw [←at_s,same,prod]
  exact ofPowerSeries_apply_pow (index v).2.one_lt _ _
end PowerfulEuclid.CoefficientGrowth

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
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem good_model_of_unit (W:WeierstrassCurve R) (unit:IsUnit W.Δ):
    (W.baseChange K).HasGoodReduction R ∧ ((W.baseChange K).minimal R).HasGoodReduction R:=by
  let E:=W.baseChange K
  letI integ:E.IsIntegral R:=⟨W,rfl⟩
  have vE:((IsDiscreteValuationRing.maximalIdeal R)).valuation K E.Δ=1:=by
    change ((IsDiscreteValuationRing.maximalIdeal R)).valuation K ((W.map (algebraMap R K)).Δ)=1
    rw [map_Δ,valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr unit
  have valE:(valuation_Δ_aux R E).val=1:=(valuation_Δ_aux_eq_of_isIntegral R E).trans vE
  let C:VariableChange K:=(E.exists_isMinimal R).choose
  let S:=C • E
  letI mins:IsMinimal R S:=(E.exists_isMinimal R).choose_spec
  have Etop:IsMinimal R E:=by
    refine ⟨⟨by simpa using integ,?_⟩⟩
    intro D _ _
    simp only [one_smul]
    exact (valuation_Δ_aux R (D • E)).property.trans_eq valE.symm
  have lt:S=C • E:=rfl
  have inv:C⁻¹ • S=E:=by rw [lt,inv_smul_smul]
  have bound:valuation_Δ_aux R ((1:VariableChange K) • S)≤valuation_Δ_aux R (C⁻¹ • S):=by
    rw [one_smul,inv]
    exact (valuation_Δ_aux R S).property.trans_eq valE.symm
  have high:=mins.val_Δ_maximal.2 (show IsIntegral R (C⁻¹ • S) from inv ▸ integ) bound
  change valuation_Δ_aux R (C⁻¹ • S) ≤ valuation_Δ_aux R ((1:VariableChange K) • S) at high
  rw [inv,one_smul] at high
  change (valuation_Δ_aux R E).val≤(valuation_Δ_aux R S).val at high
  have eq:(valuation_Δ_aux R S).val=1:=le_antisymm (valuation_Δ_aux R S).property (by simpa only [valE] using high)
  have vS:((IsDiscreteValuationRing.maximalIdeal R)).valuation K S.Δ=1:=(valuation_Δ_aux_eq_of_isIntegral R S).symm.trans eq
  letI : IsMinimal R E:=Etop
  exact ⟨HasGoodReduction.mk (W:=E) vE,HasGoodReduction.mk (W:=S) vS⟩

def baseCurve (F:Type*) [CommRing F]:WeierstrassCurve F:=⟨0,0,0,-4,0⟩

theorem base_delta {F:Type*} [CommRing F]:(baseCurve F).Δ=(2:F)^12:=by
  simp only [baseCurve,Δ,b₂,b₄,b₆,b₈]
  ring

theorem base_odd_good (two:IsUnit (2:R)):
    (baseCurve K).HasGoodReduction R ∧ ((baseCurve K).minimal R).HasGoodReduction R:=by
  have b:(baseCurve R).baseChange K=baseCurve K:=by ext <;> simp [baseCurve,baseChange,map_ofNat]
  rw [←b];apply good_model_of_unit
  rw [base_delta];exact two.pow _
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve Finset

def affineTraceCount (p:ℕ) [NeZero p]:ℕ:=
  ((univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card+1

theorem base_affine_count (p:ℕ) [Fact p.Prime] (odd:p≠2):
    Nat.card (baseCurve (ZMod p)).toAffine.Point=affineTraceCount p:=by
  let W:=baseCurve (ZMod p)
  have pos:2%p≠0:=by
    have ge:=Fact.out (p:=p.Prime) |>.two_le
    rw [Nat.mod_eq_of_lt (by omega : 2<p)]
    decide
  have nz:(2:ZMod p)≠0:=by
    intro zero
    have e:=congrArg ZMod.val zero
    simpa [ZMod.val_ofNat,pos] using e
  letI hW:W.IsElliptic:=W.isElliptic_iff.mpr (by rw [base_delta];exact (isUnit_iff_ne_zero.mpr nz).pow _)
  have same:{z:ZMod p×ZMod p|W.toAffine.Equation z.1 z.2}={z|z.2^2=z.1^3-4*z.1}:=by
    ext z
    change W.toAffine.Equation z.1 z.2 ↔ _
    rw [Affine.equation_iff]
    simp [W,baseCurve,sub_eq_add_neg]
  have E:=Nat.card_congr (Affine.pointEquiv W.toAffine)
  change Nat.card W.toAffine.Point=_
  rw [E]
  change Nat.card (Option {z:ZMod p×ZMod p // W.toAffine.Equation z.1 z.2})=_
  change Nat.card (Option ↥{z:ZMod p×ZMod p | W.toAffine.Equation z.1 z.2})=_
  rw [same]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,affineTraceCount]
  rw [Fintype.card_subtype]
  rfl

theorem trace_three:3+1-(Nat.card (baseCurve (ZMod 3)).toAffine.Point:ℤ)=0:=by
  rw [base_affine_count 3 (by decide)]
  decide +kernel

theorem trace_five:5+1-(Nat.card (baseCurve (ZMod 5)).toAffine.Point:ℤ)=2:=by
  letI : Fact (Nat.Prime 5):=⟨by decide⟩
  rw [base_affine_count 5 (by decide)]
  decide +kernel
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

variable {R:Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem lift_scale_of_power (u:Kˣ) (d:Rˣ) {n:ℕ} (hn:0<n)
    (power:(u:K)^n=algebraMap R K (d:R)):∃w:Rˣ,Units.map (algebraMap R K) w=u:=by
  obtain ⟨a,A⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=R) hn (power ▸ isIntegral_algebraMap)
  have inv:((↑u⁻¹:K)^n)=algebraMap R K (↑d⁻¹:R):=by
    have H:Units.map (algebraMap R K) d=u^n:=Units.ext power.symm
    exact congrArg (fun v:Kˣ=>(↑v⁻¹:K)) H.symm |>.trans (by simp)
  obtain ⟨b,B⟩:=IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R:=R) hn (inv ▸ isIntegral_algebraMap)
  have mul:a*b=1:=by
    apply IsFractionRing.injective R K
    rw [map_mul,A,B,map_one,Units.mul_inv]
  exact ⟨⟨a,b,mul,mul_comm a b ▸ mul⟩,Units.ext A⟩

theorem integral_change_scale (W W':WeierstrassCurve R) (u₁:IsUnit W.Δ) (u₂:IsUnit W'.Δ)
    (C:VariableChange K) (eq:C • W.baseChange K=W'.baseChange K):
    ∃w:Rˣ,Units.map (algebraMap R K) w=C.u:=by
  obtain ⟨d₁,d₁eq⟩:=u₁;obtain ⟨d₂,d₂eq⟩:=u₂
  apply lift_scale_of_power C.u (d₁/d₂) (n:=12) (by decide)
  have e:=congrArg WeierstrassCurve.Δ eq
  simp only [variableChange_Δ,baseChange,map_Δ,←d₁eq,←d₂eq] at e
  let E:Kˣ:=Units.map (algebraMap R K).toMonoidHom d₂
  have U:((C.u:K)≠0):=C.u.ne_zero
  have V:(algebraMap R K) (d₂:R)≠0:=E.ne_zero
  change (C.u:K)^12=algebraMap R K ((d₁:R)*((↑d₂⁻¹):R))
  rw [map_mul]
  have back:(algebraMap R K) ((↑d₂⁻¹):R)=((algebraMap R K) (d₂:R))⁻¹:=by simp [←Units.coe_map,RingHom.toMonoidHom_eq_coe]
  rw [back,←div_eq_mul_inv,eq_div_iff V]
  rw [Units.val_inv_eq_inv_val] at e
  field_simp [U] at e
  linear_combination -e
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve Polynomial

variable {R:Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable {K:Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem cubic_lift (r:K) (d:R) (cubic:r^3-4*r=algebraMap R K d):
    ∃x:R,algebraMap R K x=r:=by
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  refine ⟨X^3-(Polynomial.C (4:R)*X+Polynomial.C d),?_,?_⟩
  · exact monic_X_pow_sub ((degree_linear_lt (a:=(4:R)) (b:=d)).trans (by norm_num))
  · simp [map_ofNat];linear_combination cubic

theorem integral_base_variable_change (two:IsUnit (2:R)) (W':WeierstrassCurve R)
    (good:IsUnit W'.Δ) (C:VariableChange K) (eq:C • baseCurve K=W'.baseChange K):
    ∃D:VariableChange R,D.map (algebraMap R K)=C:=by
  have E:(baseCurve R).baseChange K=baseCurve K:=by ext <;> simp [baseCurve,baseChange,map_ofNat]
  obtain ⟨u,hu⟩:=integral_change_scale (baseCurve R) W' (by rw [base_delta];exact two.pow _) good C (E ▸ eq)
  obtain ⟨τ,hτ⟩:=two
  have U:algebraMap R K (u:R)=(C.u:K):=congrArg Units.val hu
  have T:algebraMap R K (τ:R)=(2:K):=by rw [hτ,map_ofNat]
  have Tinv:(algebraMap R K) (↑τ⁻¹:R) * 2=1:=by rw [←T,←map_mul,Units.inv_mul,map_one]
  have coeff₁:=congrArg WeierstrassCurve.a₁ eq
  have coeff₃:=congrArg WeierstrassCurve.a₃ eq
  have coeff₆:=congrArg WeierstrassCurve.a₆ eq
  simp only [variableChange_a₁,variableChange_a₃,variableChange_a₆,baseCurve,baseChange,map_a₁,map_a₃,map_a₆,
    mul_zero,zero_add,add_zero,sub_zero] at coeff₁ coeff₃ coeff₆
  let s:R:=(↑τ⁻¹:R)*u*W'.a₁
  let t:R:=(↑τ⁻¹:R)*(u:R)^3*W'.a₃
  have scale:((C.u:K)*(↑C.u⁻¹:K))=1:=C.u.mul_inv
  have prod (k:ℕ):((C.u:K)^k*(↑C.u⁻¹:K)^k)=1:=by rw [←mul_pow,scale,one_pow]
  have S:algebraMap R K s=C.s:=by
    dsimp only [s];rw [map_mul,map_mul,U,←coeff₁]
    calc
      _ = ((algebraMap R K) (↑τ⁻¹:R)*2)*((C.u:K)*(↑C.u⁻¹:K))*C.s:=by ring
      _ = _:=by rw [Tinv,scale,one_mul,one_mul]
  have B:algebraMap R K t=C.t:=by
    dsimp only [t];rw [map_mul,map_mul,map_pow,U,←coeff₃]
    calc
      _ = ((algebraMap R K) (↑τ⁻¹:R)*2)*((C.u:K)^3*(↑C.u⁻¹:K)^3)*C.t:=by ring
      _ = _:=by rw [Tinv,prod,one_mul,one_mul]
  obtain ⟨r,H⟩:=cubic_lift C.r ((u:R)^6*W'.a₆+t^2) (by
    rw [map_add,map_mul,map_pow,map_pow,U,B,←coeff₆]
    have e:=prod 6
    linear_combination (4*C.r-C.r^3+C.t^2)*e)
  refine ⟨⟨u,r,s,t⟩,?_⟩
  exact VariableChange.ext hu H S B
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

variable (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem base_map {R F:Type*} [CommRing R] [CommRing F] (g:R →+* F):
    (baseCurve R).map g=baseCurve F:=by ext <;> simp [baseCurve,map_ofNat]

theorem odd_minimal_reduction (two:IsUnit (2:R)):
    ∃D:VariableChange (IsLocalRing.ResidueField R),
      D • baseCurve _ = ((baseCurve K).minimal R).reduction R:=by
  let E:=baseCurve K
  let S:=E.minimal R
  let W:=integralModel R S
  let C:VariableChange K:=(E.exists_isMinimal R).choose
  have orig:C • E=W.baseChange K:=(baseChange_integralModel_eq R S).symm
  have good:HasGoodReduction R S:=(base_odd_good R K two).2
  have val: (IsDiscreteValuationRing.maximalIdeal R).valuation K (algebraMap R K W.Δ)=1:=by
    rw [integralModel_Δ_eq];exact good.goodReduction
  have unit:IsUnit W.Δ:=IsLocalRing.notMem_maximalIdeal.mp ((valuation_eq_one_iff_notMem _).mp val)
  obtain ⟨D,eq⟩:=integral_base_variable_change two W unit C orig
  have same:D • baseCurve R=W:=by
    apply WeierstrassCurve.map_injective (f:=algebraMap R K) (IsFractionRing.injective R K)
    change (D • baseCurve R).map (algebraMap R K)=W.map (algebraMap R K)
    rw [←map_variableChange,base_map,eq];exact orig
  refine ⟨D.map (IsLocalRing.residue R),?_⟩
  rw [←base_map (IsLocalRing.residue R),map_variableChange,same]
  rfl
end PowerfulEuclid.CoefficientGrowth

namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

variable {F:Type*} [Field F]

def equationCoordinates (C:VariableChange F):(F×F) ≃ (F×F) where
  toFun q:=((C.u:F)^2*q.1+C.r,(C.u:F)^3*q.2+C.s*(C.u:F)^2*q.1+C.t)
  invFun q:=((q.1-C.r)/(C.u:F)^2,(q.2-C.s*(q.1-C.r)-C.t)/(C.u:F)^3)
  left_inv q:=by ext <;> dsimp <;> field_simp <;> ring
  right_inv q:=by ext <;> dsimp <;> field_simp <;> ring

theorem equation_coordinates (W:WeierstrassCurve F) (C:VariableChange F) (q:F×F):
    (C • W).toAffine.Equation q.1 q.2 ↔ W.toAffine.Equation ((equationCoordinates C q).1)
      ((equationCoordinates C q).2):=by
  rw [Affine.equation_iff',Affine.equation_iff']
  change _ ↔ _ = 0
  simp only [equationCoordinates,Equiv.coe_fn_mk,
    variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val]
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem card_variable_change (W:WeierstrassCurve F) (C:VariableChange F)
    [W.IsElliptic] [(C • W).IsElliptic]:
    Nat.card (C • W).toAffine.Point=Nat.card W.toAffine.Point:=by
  apply Nat.card_congr
  refine (Affine.pointEquiv _).trans ((Equiv.optionCongr ?_).trans (Affine.pointEquiv _).symm)
  exact (equationCoordinates C).subtypeEquiv (equation_coordinates W C)

theorem card_map_ring_equiv {k:Type*} [Field k] (e:F ≃+* k) (W:WeierstrassCurve F)
    [W.IsElliptic] [(W.map e.toRingHom).IsElliptic]:
    Nat.card W.toAffine.Point=Nat.card (W.map e.toRingHom).toAffine.Point:=by
  apply Nat.card_congr
  refine (Affine.pointEquiv _).trans ((Equiv.optionCongr ?_).trans (Affine.pointEquiv _).symm)
  apply (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
  intro q
  change W.toAffine.Equation q.1 q.2 ↔ (W.map e.toRingHom).toAffine.Equation (e q.1) (e q.2)
  rw [Affine.equation_iff,Affine.equation_iff,←e.injective.eq_iff]
  simp
end PowerfulEuclid.CoefficientGrowth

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
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset WeierstrassCurve

theorem trace_character (p:ℕ) [Fact p.Prime] (odd:p≠2):
    (affineTraceCount p:ℤ)=(p:ℤ)+1+∑x:ZMod p,quadraticChar (ZMod p) (x^3-4*x):=by
  classical
  have ch:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have row (x:ZMod p):
      (∑y:ZMod p,if y^2=x^3-4*x then (1:ℤ) else 0)=quadraticChar (ZMod p) (x^3-4*x)+1:=by
    rw [sum_boole]
    convert quadraticChar_card_sqrts ch (x^3-4*x) using 1
    simp [Set.toFinset_ofPred]
  unfold affineTraceCount
  rw [Nat.cast_add,Finset.natCast_card_filter,Fintype.sum_prod_type]
  simp only [row,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card,Nat.cast_one]
  ring

theorem inert_character_sum (p:ℕ) [Fact p.Prime] (inert:p%4=3):
    ∑x:ZMod p,quadraticChar (ZMod p) (x^3-4*x)=0:=by
  let w:=fun x:ZMod p=>quadraticChar (ZMod p) (x^3-4*x)
  have non:¬IsSquare (-1:ZMod p):=by rw [FiniteField.isSquare_neg_one_iff,ZMod.card];exact not_not_intro inert
  have law (x:ZMod p):w (-x)= -w x:=by
    dsimp only [w]
    rw [show (-x)^3-4*(-x)=(-1)*(x^3-4*x) by ring,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr non,neg_one_mul]
  have H:(∑x:ZMod p,w (-x))=∑x:ZMod p,w x:=(Equiv.neg _).sum_comp univ w (by simp)
  simp only [law,sum_neg_distrib] at H
  change ∑x:ZMod p,w x=0
  omega

theorem inert_prime_coefficients (p:ℕ) (hp:p.Prime) (inert:p%4=3) (m:ℕ):
    (baseCurve ℚ).LFunction (p^(2*m))=(-(p:ℤ))^m ∧ (baseCurve ℚ).LFunction (p^(2*m+1))=0:=by
  letI : Fact p.Prime:=⟨hp⟩
  have odd:p≠2:=by omega
  have count:=trace_character p odd
  rw [inert_character_sum p inert,add_zero] at count
  have values (n:ℕ):(baseCurve ℚ).LFunction (p^n)=recurrence 0 p n:=by
    have e:=odd_prime_powers p hp odd n
    simpa only [count,sub_self] using e
  rw [values,values]
  induction m with
  | zero=>simp [recurrence]
  | succ m ih=>
    rw [show 2*(m+1)=2*m+2 by omega,show 2*m+2+1=(2*m+1)+2 by omega]
    simp only [recurrence,zero_mul,zero_sub,ih.1,ih.2,mul_zero,neg_zero,pow_succ]
    exact ⟨by ring,trivial⟩
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open ArithmeticFunction WeierstrassCurve Finset

theorem curve_coefficient_support {n:ℕ} (nonzero:(baseCurve ℚ).LFunction n≠0):
    ∃x y:ℕ,n=x^2+y^2:=by
  have nn:n≠0:=by intro e;simpa [e] using nonzero
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p mem inert
  let hp:=Nat.prime_of_mem_primeFactors mem
  have hs:p∈n.factorization.support:=by simpa only [Nat.support_factorization] using mem
  rw [←Nat.factorization_def n hp]
  by_contra odd
  obtain ⟨k,H⟩:=Nat.not_even_iff_odd.mp odd
  have value:=inert_prime_coefficients p hp inert k
  apply nonzero
  rw [IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) nn]
  apply Finset.prod_eq_zero hs
  rw [H];exact value.2

theorem twist_sum_supported (b N:ℕ):
    ∑n∈Finset.range N,(jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)/n=
    ∑n∈(Finset.range N).filter (fun n=>∃x y:ℕ,n=x^2+y^2),
      (jacobiSym (n:ℤ) b:ℂ)*((baseCurve ℚ).LFunction n:ℂ)/n:=by
  classical
  apply Eq.symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro n mem no
  have van:(baseCurve ℚ).LFunction n=0:=by
    by_contra nz
    exact no (Finset.mem_filter.mpr ⟨mem,curve_coefficient_support nz⟩)
  simp [van]
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

private def reduceTwo:ZMod 16 →+* ZMod 2:=ZMod.castHom (by decide : 2∣16) _
private theorem first_zero (W:WeierstrassCurve (ZMod 2)) (h:W.c₆=0):W.a₁=0:=by
  obtain ⟨a,b,c,d,e⟩:=W
  exact (show ∀a b c d e:ZMod 2,(⟨a,b,c,d,e⟩:WeierstrassCurve _).c₆=0 → a=0 by decide +kernel) a b c d e h

private theorem bad_pair (W:WeierstrassCurve (ZMod 2)) (a:W.a₁=0) (c:W.a₃=0):W.Δ=0 ∧ W.c₄=0:=by
  obtain ⟨i,j,k,l,m⟩:=W
  change i=0 at a;change k=0 at c
  subst i;subst k
  exact (show ∀b d e:ZMod 2,(⟨0,b,0,d,e⟩:WeierstrassCurve _).Δ=0 ∧ (⟨0,b,0,d,e⟩:WeierstrassCurve _).c₄=0 by decide +kernel) j l m

theorem singular_mod_sixteen (W:WeierstrassCurve (ZMod 16)) (h:W.c₆=0):¬IsUnit W.Δ ∧ ¬IsUnit W.c₄:=by
  let U:=W.map reduceTwo
  have z:U.c₆=0:=by simp [U,map_c₆,h]
  have a:=first_zero U z
  change reduceTwo W.a₁=0 at a
  have lift:∀x:ZMod 16,reduceTwo x=0 → ∃s:ZMod 16,x=2*s:=by decide +kernel
  obtain ⟨s,hs⟩:=lift W.a₁ a
  have eq:W.c₆=8*W.a₃^2:=by
    simp only [c₆,b₂,b₄,b₆,hs]
    ring_nf
    simp only [show (288:ZMod 16)=0 by decide,show (192:ZMod 16)=0 by decide,show (64:ZMod 16)=0 by decide,show (864:ZMod 16)=0 by decide,show (216:ZMod 16)= -8 by decide]
    ring
  rw [eq] at h
  have c:reduceTwo W.a₃=0:=(show ∀x:ZMod 16,8*x^2=0 → reduceTwo x=0 by decide +kernel) _ h
  obtain ⟨d,f⟩:=bad_pair U a c
  rw [show U=W.map reduceTwo from rfl,map_Δ] at d
  rw [show U=W.map reduceTwo from rfl,map_c₄] at f
  exact ⟨fun unit=>(unit.map reduceTwo).ne_zero d,fun unit=>(unit.map reduceTwo).ne_zero f⟩

theorem two_adic_additive (R:Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K:Type*) [Field K] [Algebra R K] [IsFractionRing R K] (g:R →+* ZMod 16):
    ((baseCurve K).minimal R).HasAdditiveReduction R:=by
  let S:=(baseCurve K).minimal R
  let W:=integralModel R S
  have zero:(baseCurve K).c₆=0:=by simp [baseCurve,c₆,b₂,b₄,b₆]
  have Z:S.c₆=0:=by unfold S minimal;rw [variableChange_c₆,zero,mul_zero]
  have Zw:W.c₆=0:=by
    apply IsFractionRing.injective R K
    rw [map_zero,integralModel_c₆_eq,Z]
  have bad:=singular_mod_sixteen (W.map g) (by rw [map_c₆,Zw,map_zero])
  rw [map_Δ,map_c₄] at bad
  have nonD:¬IsUnit W.Δ:=fun u=>bad.1 (u.map g)
  have non4:¬IsUnit W.c₄:=fun u=>bad.2 (u.map g)
  change HasAdditiveReduction R S
  refine ⟨?_,?_⟩
  · rw [←integralModel_Δ_eq R S,valuation_lt_one_iff_mem]
    exact by_contra fun nm=>nonD (IsLocalRing.notMem_maximalIdeal.mp nm)
  · rw [←integralModel_c₄_eq R S,valuation_lt_one_iff_mem]
    exact by_contra fun nm=>non4 (IsLocalRing.notMem_maximalIdeal.mp nm)
end PowerfulEuclid.CoefficientGrowth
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
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve ArithmeticFunction Finset

def arithmeticTrace (p:ℕ):ℤ:=if hp:p.Prime then
  letI : Fact p.Prime:=⟨hp⟩
  (p:ℤ)-((Finset.univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card
  else 0

def tracePower (p n:ℕ):ℤ:=if p=2 then if n=0 then 1 else 0 else
  (Nat.rec (motive:=fun _=>ℤ×ℤ) ((1:ℤ),arithmeticTrace p) (fun _ v=>(v.2,arithmeticTrace p*v.2-p*v.1)) n).1

def arithmeticCoeff (n:ℕ):ℤ:=if n=0 then 0 else n.factorization.prod tracePower

theorem pair_recurrence (a q:ℤ) (n:ℕ):
    Nat.rec ((1:ℤ),a) (fun _ v=>(v.2,a*v.2-q*v.1)) n=(recurrence a q n,recurrence a q (n+1)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [Nat.rec_add_one,ih];rfl

theorem powers_arithmetic (p:ℕ) (hp:p.Prime) (e:ℕ):
    (baseCurve ℚ).LFunction (p^e)=tracePower p e:=by
  by_cases two:p=2
  · subst p
    cases e with
    | zero=>simpa [tracePower] using (curve_multiplicative (baseCurve ℚ)).map_one
    | succ e=>simpa [tracePower] using (two_powers_zero (e+1) (by omega))
  letI : Fact p.Prime:=⟨hp⟩
  have T:arithmeticTrace p=(p:ℤ)+1-affineTraceCount p:=by simp [arithmeticTrace,hp,affineTraceCount]
  rw [tracePower,if_neg two,pair_recurrence,T]
  exact odd_prime_powers p hp two e

theorem arithmetic_correct (n:ℕ):(baseCurve ℚ).LFunction n=arithmeticCoeff n:=by
  by_cases zero:n=0
  · simp [arithmeticCoeff,zero]
  rw [arithmeticCoeff,if_neg zero,IsMultiplicative.multiplicative_factorization _ (curve_multiplicative _) zero]
  apply Finset.prod_congr rfl
  intro p mem
  exact powers_arithmetic p (Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using mem)) _

end PowerfulEuclid.CoefficientGrowth
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:=PowerfulEuclid.CoefficientGrowth.arithmetic_correct
