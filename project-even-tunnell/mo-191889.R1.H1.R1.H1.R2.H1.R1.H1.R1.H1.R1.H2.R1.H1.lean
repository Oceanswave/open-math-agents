import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-! Bound the actual Euler coefficients using the residue fields of the rational p-adic completions, a local recurrence, and coprime multiplicativity. Credit: @Oceanswave. -/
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

theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1:=by
  let W:=(⟨0,0,0,-4,0⟩:WeierstrassCurve ℚ)
  refine ⟨1,3,by norm_num,?_⟩
  intro n pos
  rw [norm_div,Complex.norm_natCast,one_mul]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast pos : 1≤(n:ℝ))).trans (PowerfulEuclid.CoefficientGrowth.rational_polynomial_growth W n)
