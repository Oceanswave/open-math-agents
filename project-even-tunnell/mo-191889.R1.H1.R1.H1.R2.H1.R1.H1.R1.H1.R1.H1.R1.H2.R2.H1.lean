import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
import Mathlib
/-! Prove the ordinary central value formula by Abel convergence, Poisson summation and quadratic Fourier duality. Credit: @Oceanswave. -/
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Filter Finset Topology

private theorem gaussian_strict {a b t:ℝ} (ap:0<a) (ab:a<b) (tp:0<t) (slope:1≤2*π*a^2*t) :
    b*exp (-π*b^2*t)<a*exp (-π*a^2*t) := by
  let z:=π*(b^2-a^2)*t
  have inc:1<a*π*(b+a)*t:=by
    have h:=mul_pos (mul_pos (mul_pos ap pi_pos) (sub_pos.mpr ab)) tp
    nlinarith only [h,slope]
  have gap:=mul_lt_mul_of_pos_right inc (sub_pos.mpr ab)
  have lin:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) ap.le
  have h:b<a*exp z:=by dsimp only [z] at lin ⊢;nlinarith only [gap,lin]
  have eq:-π*a^2*t=z+(-π*b^2*t):=by dsimp [z];ring
  rw [eq,Real.exp_add,←mul_assoc]
  exact mul_lt_mul_of_pos_right h (Real.exp_pos _)

private theorem quarter_odd_large {t:ℝ} (big:4≤t) :
    0<oddKernel ((1/4:ℝ):UnitAddCircle) t := by
  have H:=(hasSum_int_oddKernel (1/4) (show 0<t by linarith)).nat_add_neg_add_one
  have part (n:ℕ):0<((n:ℝ)+1/4)*exp (-π*((n:ℝ)+1/4)^2*t)+
      ((-((n:ℝ)+1))+1/4)*exp (-π*((-((n:ℝ)+1))+1/4)^2*t) := by
    let a:ℝ:=(n:ℝ)+1/4
    let b:ℝ:=(n:ℝ)+3/4
    have ap:0<a:=by dsimp [a];positivity
    have ab:a<b:=by dsimp [a,b];linarith
    have sq:1/16≤a^2:=by dsimp [a];nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    have sl:1≤2*π*a^2*t:=by
      have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity : 0≤2*π)) (show 0≤t by linarith)
      nlinarith only [e,Real.pi_gt_three,mul_le_mul_of_nonneg_left big Real.pi_pos.le]
    have g:=gaussian_strict ap ab (show 0<t by linarith) sl
    rw [show -((n:ℝ)+1)+1/4= -b by dsimp [b];ring,neg_sq]
    change 0<a*exp (-π*a^2*t)+(-b)*exp (-π*b^2*t)
    linarith only [g]
  rw [←H.tsum_eq]
  refine H.summable.tsum_pos (fun n=>?_) 0 ?_
  ·
    simpa using (part n).le
  · simpa using part 0

private theorem quarter_sin_large {t:ℝ} (big:1/4≤t) :
    0<sinKernel ((1/4:ℝ):UnitAddCircle) t := by
  let term:=fun n:ℕ=>2*(n:ℝ)*Real.sin (2*π*(1/4)*(n:ℝ))*exp (-π*(n:ℝ)^2*t)
  let sums:=fun k:ℕ=>∑n∈range (4*k),term n
  have H:HasSum term (sinKernel ((1/4:ℝ):UnitAddCircle) t):=hasSum_nat_sinKernel _ (by linarith)
  have sinTerm (n k:ℕ) : Real.sin (2*π*(1/4)*((4*n+k:ℕ):ℝ))=Real.sin ((k:ℝ)*(π/2)):=by
    push_cast
    rw [show 2*π*(1/4)*(4*(n:ℝ)+k)=(k:ℝ)*(π/2)+(n:ℝ)*(2*π) by ring,Real.sin_add_nat_mul_two_pi]
  have grow (n:ℕ):sums n<sums (n+1):=by
    dsimp only [sums]
    rw [Nat.mul_succ,sum_range_add]
    apply lt_add_of_pos_right
    let a:ℝ:=4*n+1
    let b:ℝ:=4*n+3
    have A:1≤a:=by dsimp only [a];linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have B:a<b:=by dsimp only [a,b];linarith
    have sl:1≤2*π*a^2*t:=by
      have sq:1≤a^2:=by nlinarith only [A,sq_nonneg (a-1)]
      have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by positivity : 0≤2*π)) (show 0≤t by linarith)
      nlinarith only [h,Real.pi_gt_three,mul_le_mul_of_nonneg_left big Real.pi_pos.le]
    have G:=gaussian_strict (show 0<a by linarith) B (show 0<t by linarith) sl
    have three:Real.sin ((3:ℝ)*(π/2))= -1:=by rw [show 3*(π/2)=π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
    simp only [sum_range_succ,sum_range_zero,zero_add,term,sinTerm]
    norm_num [three,show (2:ℝ)*(π/2)=π by ring] 
    dsimp only [a,b] at G
    simp only [neg_mul] at G
    linarith only [G]
  have inc:=strictMono_nat_of_lt_succ grow
  have pos:0<sums 1:=by simpa [sums] using grow 0
  apply pos.trans_le
  have inf:Tendsto (fun k:ℕ=>4*k) atTop atTop:=tendsto_atTop_mono (f:=id) (fun k=>by dsimp;omega) tendsto_id
  exact ge_of_tendsto (H.tendsto_sum_nat.comp inf) (eventually_atTop.2 ⟨1,fun k h=>inc.monotone h⟩)

theorem quarter_theta_pos {t:ℝ} (pos:0<t) :
    0<oddKernel ((1/4:ℝ):UnitAddCircle) t := by
  by_cases big:4≤t
  · exact quarter_odd_large big
  · rw [oddKernel_functional_equation]
    exact mul_pos (by positivity) (quarter_sin_large ((le_div_iff₀ pos).mpr (by linarith)))
end PowerfulEuclid.Theta
namespace PowerfulEuclid.CoefficientGrowth
open Finset

def signInverseOrbit {F:Type*} [Field F] [DecidableEq F] (x:F):Finset F:={x,-x,x⁻¹,-x⁻¹}

theorem signInverseOrbit_eq {F:Type*} [Field F] [DecidableEq F] {x y:F}:
    signInverseOrbit y=signInverseOrbit x ↔ y∈signInverseOrbit x:=by
  constructor
  · intro eq
    rw [←eq];simp [signInverseOrbit]
  · intro mem
    simp only [signInverseOrbit,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> ext u <;>
      simp only [signInverseOrbit,mem_insert,mem_singleton,neg_neg,inv_inv,inv_neg] <;> tauto

theorem cardinal_four_orbits {F:Type*} [Field F] [DecidableEq F] (S:Finset F)
    (free:∀x∈S,x≠-x ∧ x≠x⁻¹ ∧ x≠-x⁻¹) (closed:∀x∈S,∀y∈signInverseOrbit x,y∈S):4∣S.card:=by
  classical
  rw [card_eq_sum_card_image signInverseOrbit S]
  apply dvd_sum
  intro set mem
  obtain ⟨x,hx,rfl⟩:=mem_image.mp mem
  have fiber:S.filter (fun y=>signInverseOrbit y=signInverseOrbit x)=signInverseOrbit x:=by
    ext y
    simp only [mem_filter,signInverseOrbit_eq]
    exact and_iff_right_of_imp (closed x hx y)
  rw [fiber]
  obtain ⟨a,b,c⟩:=free x hx
  have d:-x≠x⁻¹:=by intro eq;exact c (by rw [←eq,neg_neg])
  have e:-x≠-x⁻¹:=by simpa using b
  have g:x⁻¹≠-x⁻¹:=by
    intro eq
    have v:=congrArg (Inv.inv:F→F) eq
    exact a (by simpa only [inv_inv,inv_neg] using v)
  simp [signInverseOrbit,a,b,c,d,e,g]
end PowerfulEuclid.CoefficientGrowth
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
namespace PowerfulEuclid.CoefficientGrowth
open Finset WeierstrassCurve ArithmeticFunction

theorem trace_strict_bound (p:ℕ) [Fact p.Prime] (odd:p≠2):|arithmeticTrace p| ≤ (p:ℤ)-3:=by
  classical
  let hp:p.Prime:=Fact.out
  let w:=fun x:ZMod p=>quadraticChar (ZMod p) (x^3-4*x)
  have two:(2:ZMod p)≠0:=by
    intro h
    have size:2<p:=lt_of_le_of_ne hp.two_le (Ne.symm odd)
    have eq:=congrArg ZMod.val h
    simpa [ZMod.val_ofNat,Nat.mod_eq_of_lt size] using eq
  have dist:(2:ZMod p)≠ -2:=by
    intro h
    apply mul_ne_zero two two
    linear_combination h
  let roots:Finset (ZMod p):={0,2,-2}
  have nr:roots.card=3:=by simp [roots,two,Ne.symm two,dist]
  have vanish (x:ZMod p) (mem:x∈roots):w x=0:=by
    simp only [roots,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> unfold w <;> convert (quadraticChar_zero (F:=ZMod p)) using 2 <;> ring
  have b (x:ZMod p):|w x|≤1:=by
    rcases quadraticChar_isQuadratic (ZMod p) (x^3-4*x) with h|h|h <;> unfold w <;> rw [h] <;> norm_num
  have eq:arithmeticTrace p= -∑x,w x:=by
    have T:=trace_character p odd
    unfold arithmeticTrace
    simp only [dif_pos hp]
    unfold affineTraceCount at T
    push_cast at T
    dsimp only [w]
    linarith
  rw [eq,abs_neg]
  calc
    _ ≤ ∑x:ZMod p,|w x|:=Finset.abs_sum_le_sum_abs w univ
    _ ≤ ∑x:ZMod p,if x∈roots then (0:ℤ) else 1:=by
      apply sum_le_sum
      intro x _
      split_ifs with h
      · simp [vanish x h]
      · exact b x
    _ = (p:ℤ)-3:=by
      classical
      rw [show (∑x:ZMod p,if x∈roots then (0:ℤ) else 1)=∑x:ZMod p,if x∉roots then (1:ℤ) else 0 by simp]
      rw [sum_boole]
      have sub:univ.filter (fun x:ZMod p=>x∉roots)=univ\roots:=by ext;simp
      rw [sub,card_sdiff,Finset.inter_univ,card_univ,ZMod.card,nr,Nat.cast_sub (by have:=hp.two_le;omega),Nat.cast_ofNat]

theorem strict_recurrence_bound {p t:ℤ} (P:3≤p) (T:|t|≤p-3) (e:ℕ):
    |recurrence t p e|≤(p-1)^e:=by
  induction e using Nat.twoStepInduction with
  | zero=>simp [recurrence]
  | one=>simp only [recurrence,pow_one];omega
  | more n h₀ h₁=>
    calc
      _ ≤ |t*recurrence t p (n+1)|+|p*recurrence t p n|:=abs_sub _ _
      _ ≤ (p-3)*(p-1)^(n+1)+p*(p-1)^n:=by
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤p by omega)]
        exact add_le_add (mul_le_mul T h₁ (abs_nonneg _) (by omega)) (mul_le_mul_of_nonneg_left h₀ (by omega))
      _ ≤ (p-1)^(n+2):=by
        have h:=mul_nonneg (show 0≤p-2 by omega) (pow_nonneg (show 0≤p-1 by omega) n)
        simp only [pow_succ]
        nlinarith only [h]

theorem strict_prime_power_bound (p:ℕ) (hp:p.Prime) (e:ℕ):
    |(baseCurve ℚ).LFunction (p^e)|≤((p:ℤ)-1)^e:=by
  by_cases even:p=2
  · subst p;cases e with
    | zero=>simp [(curve_multiplicative _).map_one]
    | succ e=>rw [two_powers_zero _ (by omega)];simp
  letI : Fact p.Prime:=⟨hp⟩
  rw [powers_arithmetic p hp,tracePower,if_neg even,pair_recurrence]
  exact strict_recurrence_bound (by exact_mod_cast (show 3≤p by have:=hp.two_le;omega)) (trace_strict_bound p even) e

theorem linear_growth (n:ℕ):‖((baseCurve ℚ).LFunction n:ℂ)‖≤(n:ℝ):=by
  suffices h:‖((baseCurve ℚ).LFunction n:ℂ)‖≤(n:ℝ)^1 by simpa using h
  apply prime_powers_suffice (curve_multiplicative _) 1 _ n
  intro p e hp _
  rw [Complex.norm_intCast,pow_one]
  have h: |(baseCurve ℚ).LFunction (p^e)|≤(p:ℤ)^e:=(strict_prime_power_bound p hp e).trans (pow_le_pow_left₀ (by have:=hp.two_le;omega) (by omega) _)
  exact_mod_cast h
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex
noncomputable def legendreC (F:Type*) [Field F] [Fintype F] [DecidableEq F]:MulChar F ℂ:=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem legendreC_value {F:Type*} [Field F] [Fintype F] [DecidableEq F] (v:F):
    legendreC F v=(quadraticChar F v:ℂ):=rfl

theorem quartic_sqrt (p:ℕ) [Fact p.Prime] (split:p%4=1):
    ∃χ:MulChar (ZMod p) ℂ,orderOf χ=4 ∧ χ^2=legendreC (ZMod p):=by
  let F:=ZMod p
  have d:4∣Fintype.card F-1:=by change 4∣Fintype.card (ZMod p)-1;rw [ZMod.card];omega
  obtain ⟨χ,O⟩:=MulChar.exists_mulChar_orderOf F d Complex.isPrimitiveRoot_I
  have ch:ringChar F≠2:=by change ringChar (ZMod p)≠2;rw [ZMod.ringChar_zmod_n];omega
  have non:legendreC F≠1:=by
    obtain ⟨v,minus⟩:=quadraticChar_exists_neg_one' ch
    intro e
    have h:=congrArg (fun a:MulChar F ℂ=>a v) e
    change (quadraticChar F v:ℂ)=(1:MulChar F ℂ) v at h
    norm_num [minus] at h
  have chiNon:χ^2≠1:=by
    intro e
    have d:=orderOf_dvd_of_pow_eq_one e
    rw [O] at d
    norm_num at d
  let E:=MulChar.equiv_rootsOfUnity F ℂ
  let V:=fun t:MulChar F ℂ=>((E t).val.val:ℂ)
  have inject:Function.Injective V:=Units.val_injective.comp (Subtype.val_injective.comp E.injective)
  have neg (t:MulChar F ℂ) (sq:t^2=1) (ne:t≠1):V t= -1:=by
    have h:=congrArg V sq
    have one:V 1=1:=by simp [V]
    have S:(V t)^2=1:=by simpa [V] using h
    exact (sq_eq_one_iff.mp S).resolve_left (fun v=>ne (inject (v.trans one.symm)))
  have pow4:χ^4=1:=O ▸ pow_orderOf_eq_one χ
  have charSq:(legendreC F)^2=1:=((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
  refine ⟨χ,O,inject ((neg _ ?_ chiNon).trans (neg _ charSq non).symm)⟩
  rwa [←pow_mul]

theorem jacobi_absolute {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (h:ringChar ℂ ≠ringChar F) (χ ψ:MulChar F ℂ) (X:χ≠1) (Y:ψ≠1) (XY:χ*ψ≠1):
    ‖jacobiSum χ ψ‖=Real.sqrt (Fintype.card F):=by
  have C:star (jacobiSum χ ψ)=jacobiSum χ⁻¹ ψ⁻¹:=by
    simp only [jacobiSum,star_sum,star_mul,MulChar.star_apply',mul_comm]
  have H:=jacobiSum_mul_jacobiSum_inv h X Y XY
  rw [←C] at H
  have N:=congrArg norm H
  rw [norm_mul,norm_star,Complex.norm_natCast] at N
  have sq:=Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F) : (0:ℝ)≤_)
  nlinarith only [N,sq,Real.sqrt_nonneg (Fintype.card F),norm_nonneg (jacobiSum χ ψ)]
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

theorem sum_over_squares {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (ch:ringChar F≠2) (g:F→ℂ):
    ∑x:F,g (x^2)=∑y:F,(1+legendreC F y)*g y:=by
  classical
  have fib:=Finset.sum_fiberwise_of_maps_to' (s:=(univ:Finset F)) (t:=univ) (g:=fun x:F=>x^2) (fun i _=>mem_univ _) g
  rw [←fib]
  apply sum_congr rfl
  intro y _
  rw [sum_const,nsmul_eq_mul]
  congr 1
  have count:=quadraticChar_card_sqrts ch y
  have H:((univ.filter (fun x:F=>x^2=y)).card:ℤ)=quadraticChar F y+1:=by simpa [Set.toFinset_ofPred] using count
  rw [legendreC_value,add_comm]
  exact_mod_cast H

theorem arithmetic_character (p:ℕ) [Fact p.Prime] (odd:p≠2):
    (arithmeticTrace p:ℂ)= -∑x:ZMod p,legendreC _ (x^3-4*x):=by
  have hp:p.Prime:=Fact.out
  have eq:=trace_character p odd
  unfold affineTraceCount at eq
  push_cast at eq
  have H:arithmeticTrace p= -∑x:ZMod p,quadraticChar _ (x^3-4*x):=by
    unfold arithmeticTrace
    simp only [dif_pos hp]
    linarith only [eq]
  rw [H,Int.cast_neg,Int.cast_sum]
  rfl

theorem split_jacobi_trace (p:ℕ) [Fact p.Prime] (odd:p≠2) (χ:MulChar (ZMod p) ℂ)
    (sq:χ^2=legendreC (ZMod p)):
    (arithmeticTrace p:ℂ)= -legendreC (ZMod p) (-8)*
      (jacobiSum χ (legendreC (ZMod p))+jacobiSum (χ*legendreC (ZMod p)) (legendreC (ZMod p))):=by
  let eta:=legendreC (ZMod p)
  have two:(2:ZMod p)≠0:=by
    intro h
    have hp:p.Prime:=Fact.out
    have size:2<p:=lt_of_le_of_ne hp.two_le (Ne.symm odd)
    have eq:=congrArg ZMod.val h
    simpa [ZMod.val_ofNat,Nat.mod_eq_of_lt size] using eq
  have ch:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have law (x:ZMod p):eta x=χ (x^2):=by
    rw [map_pow,←MulChar.pow_apply' χ (by decide : 2≠0),sq]
  have S:∑x:ZMod p,eta (x^3-4*x)=∑x:ZMod p,eta ((2*x)^3-4*(2*x)):=by
    exact ((Equiv.mulLeft₀ (2:ZMod p) two).sum_comp univ (fun x=>eta (x^3-4*x)) (by simp)).symm
  let g:=fun v:ZMod p=>χ v*eta (1-v)
  have row (x:ZMod p):eta ((2*x)^3-4*(2*x))=eta (-8)*g (x^2):=by
    rw [show (2*x)^3-4*(2*x)=(-8)*x*(1-x^2) by ring,map_mul,map_mul,law x]
    dsimp only [g];ring
  rw [arithmetic_character p odd]
  change -(∑x:ZMod p,eta (x^3-4*x))= -eta (-8)*_
  rw [S];simp only [row,←mul_sum,neg_mul]
  congr 2
  rw [sum_over_squares ch g,jacobiSum,jacobiSum,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  change (1+eta x)*(χ x*eta (1-x))=χ x*eta (1-x)+(χ x*eta x)*eta (1-x)
  ring
end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset

private noncomputable def g {F:Type*} [Field F] [Fintype F] [DecidableEq F] (x:F):ℤ:=
  quadraticChar F (x*(1-x^2))

private theorem g_neg {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (sq:IsSquare (-1:F)) (x:F):g (-x)=g x:=by
  have k:quadraticChar F (-1)=1:=(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr sq
  simp only [g,show -x*(1-(-x)^2)=(-1)*(x*(1-x^2)) by ring,map_mul,k,one_mul]

private theorem g_inv {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (sq:IsSquare (-1:F)) (x:F) (nz:x≠0):g x⁻¹=g x:=by
  have k:quadraticChar F (-1)=1:=(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr sq
  have four:quadraticChar F (x⁻¹^4)=1:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact quadraticChar_sq_one' (pow_ne_zero _ (inv_ne_zero nz))
  have I:x⁻¹*(1-(x⁻¹)^2)=(-1)*(x*(1-x^2))*(x⁻¹)^4:=by field_simp;ring
  simp only [g,I,map_mul,k,four,one_mul,mul_one]

private theorem g_zero {F:Type*} [Field F] [Fintype F] [DecidableEq F] {x:F}:
    g x=0 ↔ x=0 ∨ x=1 ∨ x= -1:=by
  rw [g,quadraticChar_eq_zero_iff,mul_eq_zero,sub_eq_zero,eq_comm (a:=1),sq_eq_one_iff]

private theorem negative_quartets {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (ch:ringChar F≠2) (sq:IsSquare (-1:F)):
    4∣(univ.filter (fun x:F=>g x= -1)).card:=by
  classical
  apply cardinal_four_orbits
  · intro x hx
    have H:=mem_filter.mp hx |>.2
    have K:¬(x=0 ∨ x=1 ∨ x= -1):=fun a=>by have:=g_zero.mpr a;omega
    have nz:x≠0:=fun h=>K (Or.inl h)
    refine ⟨fun eq=>nz ((Ring.eq_self_iff_eq_zero_of_char_ne_two ch).mp eq.symm),?_,?_⟩
    · intro eq
      have v:x^2=1:=by calc
        x^2=x*x⁻¹:=by rw [pow_two,←eq]
        _=1:=mul_inv_cancel₀ nz
      exact K (Or.inr (sq_eq_one_iff.mp v))
    · intro eq
      have v:x^2= -1:=by calc
        x^2=x*(-x⁻¹):=by rw [pow_two,←eq]
        _= -1:=by rw [mul_neg,mul_inv_cancel₀ nz]
      have fs:x*(1-x^2)=(1+x)^2:=by linear_combination -(x+1)*v
      exact (quadraticChar_neg_one_iff_not_isSquare.mp H) (fs ▸ IsSquare.sq _)
  · intro x hx y hy
    have H:=mem_filter.mp hx |>.2
    have nz:x≠0:=fun h=>by have:=g_zero.mpr (Or.inl h);omega
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [signInverseOrbit,mem_insert,mem_singleton] at hy
    rcases hy with eq|eq|eq|eq <;> rw [eq] <;> simp only [g_neg sq,g_inv sq x nz,H]

theorem split_character_sum_mod_eight {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    (∑x:ZMod p,g x) ≡ (p:ℤ)-3 [ZMOD 8]:=by
  classical
  have ch:ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n];omega
  have sq:IsSquare (-1:ZMod p):=FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card];omega)
  let S:=univ.filter (fun x:ZMod p=>g x= -1)
  let Z:=univ.filter (fun x:ZMod p=>g x=0)
  have Zeq:Z={0,1,-1}:=by ext x;simp [Z,g_zero]
  have distinct:(1:ZMod p)≠ -1:=fun E=>(one_ne_zero ((Ring.eq_self_iff_eq_zero_of_char_ne_two ch).mp E.symm))
  have Zc:Z.card=3:=by rw [Zeq];simp [distinct]
  obtain ⟨v,V⟩:=negative_quartets ch sq
  have Ssize:(S.card:ℤ)=4*v:=by exact_mod_cast V
  have row (x:ZMod p):g x=1-(if g x=0 then (1:ℤ) else 0)-2*(if g x= -1 then (1:ℤ) else 0):=by
    rcases quadraticChar_isQuadratic (ZMod p) (x*(1-x^2)) with h|h|h <;> change g x=_ at h <;> rw [h] <;> decide
  have J:∑x:ZMod p,g x=(p:ℤ)-(Z.card:ℤ)-2*(S.card:ℤ):=by
    rw [Finset.sum_congr rfl (fun x _=>row x)]
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum]
    simp [S,Z]
  rw [J,Zc,Ssize]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨v,by push_cast;ring⟩

end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset

theorem split_trace_mod_eight {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    arithmeticTrace p ≡ 2 [ZMOD 8]:=by
  classical
  have odd:p≠2:=by omega
  have hp:p.Prime:=Fact.out
  have two:(2:ZMod p)≠0:=by
    intro h
    have div:=(ZMod.natCast_eq_zero_iff 2 p).mp h
    have:=Nat.le_of_dvd (by decide : 0<2) div
    have:=hp.two_le;omega
  let eta:=quadraticChar (ZMod p)
  have count:=trace_character p odd
  have trace:arithmeticTrace p= -∑x:ZMod p,eta (x^3-4*x):=by
    unfold arithmeticTrace
    simp only [dif_pos hp]
    unfold affineTraceCount at count
    push_cast at count
    change _= -∑x:ZMod p,quadraticChar _ (x^3-4*x)
    linarith only [count]
  have S:∑x:ZMod p,eta (x^3-4*x)=∑x:ZMod p,eta ((2*x)^3-4*(2*x)):=by
    exact ((Equiv.mulLeft₀ (2:ZMod p) two).sum_comp univ (fun x=>eta (x^3-4*x)) (by simp)).symm
  have row (x:ZMod p):eta ((2*x)^3-4*(2*x))=eta (-8)*PowerfulEuclid.CoefficientGrowth.g x:=by
    rw [show (2*x)^3-4*(2*x)=(-8)*(x*(1-x^2)) by ring,map_mul];rfl
  rw [S] at trace
  simp only [row,←mul_sum] at trace
  have one:eta (-1)=1:=(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by rw [ZMod.card];omega))
  have twoValue:eta (2:ZMod p)=legendreSym p 2:=by simp [legendreSym,eta]
  have scalar:eta (-8)=ZMod.χ₈ p:=by
    rw [show (-8:ZMod p)=(-1)*2^2*2 by ring,map_mul,map_mul,one,one_mul]
    have q:eta (2^2)=1:=quadraticChar_sq_one' two
    rw [q,one_mul,twoValue,legendreSym.at_two odd]
  have base:=split_character_sum_mod_eight form
  have ded:=base.mul_left (-(ZMod.χ₈ p))
  have T:arithmeticTrace p= -ZMod.χ₈ p*(∑x:ZMod p,PowerfulEuclid.CoefficientGrowth.g x):=by rw [trace,scalar,neg_mul]
  rw [T]
  apply ded.trans
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> change _%8=_ <;> omega

end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

def GaussianCoordinates (z:ℂ):Prop:=∃a b:ℤ,z=(a:ℂ)+(b:ℂ)*I

private theorem gaussian_add {u v:ℂ} (U:GaussianCoordinates u) (V:GaussianCoordinates v):
    GaussianCoordinates (u+v):=by
  obtain ⟨a,b,rfl⟩:=U;obtain ⟨c,d,rfl⟩:=V
  exact ⟨a+c,b+d,by push_cast;ring⟩

private theorem gaussian_times_int {u:ℂ} (U:GaussianCoordinates u) (v:ℤ):
    GaussianCoordinates (u*v):=by
  obtain ⟨a,b,rfl⟩:=U
  exact ⟨a*v,b*v,by push_cast;ring⟩

private theorem quartic_value {p:ℕ} [Fact p.Prime] (χ:MulChar (ZMod p) ℂ)
    (power:χ^4=1) (x:ZMod p):GaussianCoordinates (χ x):=by
  by_cases zero:x=0
  · subst x;exact ⟨0,0,by simp [MulChar.map_zero]⟩
  have X:=congrArg (fun f:MulChar (ZMod p) ℂ=>f x) power
  have four:(χ x)^4=1:=by simpa only [MulChar.pow_apply' χ (by decide : 4≠0),MulChar.one_apply (isUnit_iff_ne_zero.mpr zero)] using X
  have half:(χ x)^2=1 ∨ (χ x)^2= -1:=sq_eq_one_iff.mp (by convert four using 1 <;> ring)
  rcases half with pos|neg
  · rcases sq_eq_one_iff.mp pos with plus|minus
    · exact ⟨1,0,by simp [plus]⟩
    · exact ⟨-1,0,by simp [minus]⟩
  · have H:(χ x)^2=I^2:=neg.trans I_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with plus|minus
    · exact ⟨0,1,by simp [plus]⟩
    · exact ⟨0,-1,by simp [minus]⟩

theorem quartic_jacobi_gaussian {p:ℕ} [Fact p.Prime] (χ:MulChar (ZMod p) ℂ) (power:χ^4=1):
    GaussianCoordinates (jacobiSum χ (legendreC (ZMod p))):=by
  classical
  have S (t:Finset (ZMod p)):GaussianCoordinates (∑x∈t,χ x*legendreC _ (1-x)):=by
    induction t using Finset.induction_on with
    | empty=>exact ⟨0,0,by simp⟩
    | insert a t miss ih=>
      rw [Finset.sum_insert miss]
      exact gaussian_add (gaussian_times_int (quartic_value χ power a) _) ih
  exact S univ

theorem split_gaussian_trace {p m:ℕ} [Fact p.Prime] (form:p=4*m+1):
    ∃x y:ℤ,(p:ℤ)=x^2+y^2 ∧ x≡1 [ZMOD 4] ∧ arithmeticTrace p=2*x:=by
  have hp:p.Prime:=Fact.out
  have odd:p≠2:=by omega
  let eta:=legendreC (ZMod p)
  obtain ⟨χ,O,sq⟩:=quartic_sqrt p (by omega)
  change χ^2=eta at sq
  have char_ne:ringChar ℂ≠ringChar (ZMod p):=by rw [ringChar.eq_zero,ZMod.ringChar_zmod_n];exact hp.ne_zero.symm
  have non (k:ℕ) (small:0<k) (less:k<4):χ^k≠1:=by
    intro h
    have d:=orderOf_dvd_of_pow_eq_one h
    rw [O] at d
    exact (Nat.le_of_dvd small d).not_gt less
  have X:χ≠1:=by simpa using non 1 (by decide) (by decide)
  have Y:eta≠1:=sq ▸ non 2 (by decide) (by decide)
  have cube:χ*eta=χ^3:=by rw [←sq];group
  have pow4:χ^4=1:=O ▸ pow_orderOf_eq_one χ
  have XY:χ*eta≠1:=cube ▸ non 3 (by decide) (by decide)
  let J:=jacobiSum χ eta
  have absolute:‖J‖=Real.sqrt p:=by simpa [J,ZMod.card] using jacobi_absolute char_ne χ eta X Y XY
  obtain ⟨a,b,H⟩:=quartic_jacobi_gaussian χ pow4
  change J=(a:ℂ)+(b:ℂ)*I at H
  have ar:J.re=a:=by rw [H];simp
  have bi:J.im=b:=by rw [H];simp
  have norm:=congrArg (fun u:ℝ=>u^2) absolute
  change ‖J‖^2=(Real.sqrt p)^2 at norm
  rw [Complex.sq_norm,Complex.normSq_apply,ar,bi,Real.sq_sqrt (Nat.cast_nonneg _)] at norm
  have sums:(p:ℤ)=a^2+b^2:=by exact_mod_cast (show (p:ℝ)=(a:ℝ)^2+(b:ℝ)^2 by nlinarith only [norm])
  have inv1:χ⁻¹=χ*eta:=by apply (inv_eq_iff_mul_eq_one).mpr;rw [←sq];calc
            _=χ^4:=by group
            _=1:=pow4
  have inv2:eta⁻¹=eta:=by apply (inv_eq_iff_mul_eq_one).mpr;rw [←sq];calc
            _=χ^4:=by group
            _=1:=pow4
  have conj:star J=jacobiSum (χ*eta) eta:=by
    change star (jacobiSum χ eta)=_
    rw [←inv1,←inv2]
    simp only [jacobiSum,star_sum,star_mul,MulChar.star_apply',mul_comm,inv2]
  let sign:ℤ:=quadraticChar (ZMod p) (-8)
  have nz:(-8:ZMod p)≠0:=by
    intro Z
    have v:(8:ZMod p)=0:=neg_eq_zero.mp Z
    have d:=(ZMod.natCast_eq_zero_iff 8 p).mp v
    have small:=Nat.le_of_dvd (by decide : 0<8) d
    have:=hp.two_le
    have eq:p=5:=by omega
    rw [eq] at d;norm_num at d
  have unit:sign^2=1:=quadraticChar_sq_one nz
  have trace:=split_jacobi_trace p odd χ sq
  change (arithmeticTrace p:ℂ)= -(sign:ℂ)*(J+jacobiSum (χ*eta) eta) at trace
  rw [←conj,Complex.star_def,Complex.add_conj,ar] at trace
  have val:arithmeticTrace p=2*(-sign*a):=by
    exact_mod_cast (show (arithmeticTrace p:ℂ)=2*(-(sign:ℂ)*(a:ℂ)) by rw [trace];push_cast;ring)
  have C:=split_trace_mod_eight form
  rw [val] at C
  refine ⟨-sign*a,b,?_,?_,val⟩
  · rw [mul_pow,neg_sq,unit,one_mul,sums]
  · change _%4=1
    change _%8=2 at C
    omega

end PowerfulEuclid.CoefficientGrowth
namespace PowerfulGaussian

structure SplitPrime where
  p : ℕ
  a : ℤ
  b : ℤ
  prime : p.Prime
  norm_eq : a^2+b^2=p
  nonzero : ¬(p:ℤ)∣b

def norm (z:ℤ×ℤ) := z.1^2+z.2^2
def mul (a b:ℤ) (z:ℤ×ℤ) : ℤ×ℤ := (a*z.1-b*z.2,b*z.1+a*z.2)

theorem norm_mul (a b:ℤ) (z:ℤ×ℤ) : norm (mul a b z)=(a^2+b^2)*norm z := by
  unfold norm mul;ring

theorem SplitPrime.divide (q:SplitPrime) {X Y k:ℤ} (eq:X^2+Y^2=q.p*k) :
    ∃ s:ℤ,(s=q.b ∨ s= -q.b) ∧ ∃ u:ℤ×ℤ,norm u=k ∧ (X,Y)=mul q.a s u := by
  letI : Fact q.p.Prime:=⟨q.prime⟩
  have div:(q.p:ℤ)∣X^2+Y^2:=⟨k,eq⟩
  have ediv:(q.p:ℤ)∣q.a^2+q.b^2:=q.norm_eq ▸ dvd_refl _
  have ed:((q.a:ZMod q.p)^2+(q.b:ZMod q.p)^2)=0:=by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ediv
  have zd:((X:ZMod q.p)^2+(Y:ZMod q.p)^2)=0:=by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  have prod_:((q.a:ZMod q.p)*X+q.b*Y)*(q.a*X-q.b*Y)=0:=by
    linear_combination (q.a:ZMod q.p)^2*zd-(Y:ZMod q.p)^2*ed
  obtain ⟨s,sign,r1⟩:∃ s:ℤ,(s=q.b ∨ s= -q.b) ∧ (q.a:ZMod q.p)*X+s*Y=0:=by
    rcases mul_eq_zero.mp prod_ with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · refine ⟨_,Or.inr rfl,?_⟩;push_cast;linear_combination h
  have ns:q.a^2+s^2=(q.p:ℤ):=by rcases sign with h|h <;> simpa [h] using q.norm_eq
  have s0:(s:ZMod q.p)≠0:=by
    have b0:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd q.b q.p).mp q.nonzero
    rcases sign with h|h <;> simp [h,b0]
  have vz:(q.a:ZMod q.p)^2+s^2=0:=by
    have d:(q.p:ℤ)∣q.a^2+s^2:=ns ▸ dvd_refl _
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have r2:(q.a:ZMod q.p)*Y-s*X=0:=by
    apply (mul_eq_zero.mp (show (s:ZMod q.p)*(q.a*Y-s*X)=0 by
      linear_combination (q.a:ZMod q.p)*r1-(X:ZMod q.p)*vz)).resolve_left s0
  have du:(q.p:ℤ)∣q.a*X+s*Y:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using r1)
  have dv:(q.p:ℤ)∣q.a*Y-s*X:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using r2)
  obtain ⟨u,hu⟩:=du
  obtain ⟨v,hv⟩:=dv
  have nz:(q.p:ℤ)≠0:=by exact_mod_cast q.prime.ne_zero
  have ex:X=q.a*u-s*v:=by
    apply mul_left_cancel₀ nz
    linear_combination -X*ns+q.a*hu-s*hv
  have ey:Y=s*u+q.a*v:=by
    apply mul_left_cancel₀ nz
    linear_combination -Y*ns+s*hu+q.a*hv
  have rep:(X,Y)=mul q.a s (u,v):=Prod.ext ex ey
  refine ⟨s,sign,(u,v),?_,rep⟩
  apply mul_left_cancel₀ nz
  calc
    (q.p:ℤ)*norm (u,v)=norm (mul q.a s (u,v)):=by rw [norm_mul,ns]
    _=q.p*k:=by rw [←rep];exact eq

def size : List SplitPrime → ℤ
  | []=>1
  | q::qs=>q.p*size qs

def forms : List SplitPrime → List (ℤ×ℤ)
  | []=>[(1,0),(-1,0),(0,1),(0,-1)]
  | q::qs=>(forms qs).flatMap fun z=>[mul q.a q.b z,mul q.a (-q.b) z]

theorem forms_complete (qs:List SplitPrime) (z:ℤ×ℤ) : norm z=size qs ↔ z∈forms qs := by
  induction qs generalizing z with
  | nil=>
    obtain ⟨X,Y⟩:=z
    simp only [size,norm,forms,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · intro h
      have cap (a b:ℤ) (v:a^2+b^2=1) : -1≤a ∧ a≤1:=by
        constructor <;> by_contra! g
        · have lo:a≤ -2:=by omega
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a+2≤0 by omega) (show a-2≤0 by omega),sq_nonneg b]
        · have lo:2≤a:=by omega
          nlinarith [mul_nonneg (show 0≤a+2 by omega) (show 0≤a-2 by omega),sq_nonneg b]
      obtain ⟨a,b⟩:=cap X Y h
      obtain ⟨c,d⟩:=cap Y X (by linarith only [h])
      interval_cases X <;> interval_cases Y <;> norm_num at *
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  | cons q qs ih=>
    constructor
    · intro h
      obtain ⟨s,sign,u,eq,rep⟩:=q.divide h
      rw [show z=(z.1,z.2) by rfl,rep]
      apply List.mem_flatMap.mpr
      exact ⟨u,(ih u).mp eq,by rcases sign with w|w <;> simp [w]⟩
    · intro hit
      obtain ⟨u,mem,h⟩:=List.mem_flatMap.mp hit
      have eq:=(ih u).mpr mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [size,norm_mul,eq,q.norm_eq]

end PowerfulGaussian

namespace PowerfulEuclid.CoefficientGrowth

private theorem nonzero_second {p:ℕ} [Fact p.Prime] {x y:ℤ} (H:(p:ℤ)=x^2+y^2):¬(p:ℤ)∣y:=by
  intro d
  have hp:p.Prime:=Fact.out
  have pos:0<(p:ℤ):=by exact_mod_cast hp.pos
  have zero:((y:ZMod p))=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  have cast:=congrArg (fun z:ℤ=>(z:ZMod p)) H
  push_cast at cast
  rw [ZMod.natCast_self,zero,zero_pow (by decide),add_zero] at cast
  have dx:((p:ℤ)∣x):=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (sq_eq_zero_iff.mp cast.symm)
  obtain ⟨a,A⟩:=dx;obtain ⟨b,B⟩:=d
  have id:(p:ℤ)*(p*(a^2+b^2))=p*1:=by rw [A,B] at H;linear_combination -H
  have unit:=mul_left_cancel₀ pos.ne' id
  have D:(p:ℤ)∣1:=⟨_,unit.symm⟩
  have cap:=Int.le_of_dvd (by decide : (0:ℤ)<1) D
  have :=hp.two_le;omega

private theorem second_even {p m:ℕ} {x y:ℤ} (form:p=4*m+1) (H:(p:ℤ)=x^2+y^2)
    (sign:x≡1 [ZMOD 4]):y%2=0:=by
  have xpar:x%2=1:=by change x%4=1 at sign;omega
  have ppar:(p:ℤ)%2=1:=by omega
  have h:=congrArg (fun a:ℤ=>a%2) H
  change (p:ℤ)%2=(x^2+y^2)%2 at h
  rw [ppar,Int.add_emod,pow_two,pow_two,Int.mul_emod x x,Int.mul_emod y y,xpar] at h
  rcases Int.emod_two_eq_zero_or_one y with eq|eq
  · exact eq
  · rw [eq] at h;norm_num at h

theorem split_trace_from_squares {p m:ℕ} [Fact p.Prime] {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]):arithmeticTrace p=2*x:=by
  obtain ⟨a,b,ab,choose,trace⟩:=split_gaussian_trace form
  let q:PowerfulGaussian.SplitPrime:=⟨p,a,b,Fact.out,ab.symm,nonzero_second ab⟩
  have hit: (x,y)∈PowerfulGaussian.forms [q]:=(PowerfulGaussian.forms_complete [q] (x,y)).mp
    (by simpa [PowerfulGaussian.norm,PowerfulGaussian.size,q] using rep.symm)
  have B:=second_even form ab choose
  change a%4=1 at choose
  change x%4=1 at sign
  simp [PowerfulGaussian.forms,PowerfulGaussian.mul,q] at hit
  have id:a=x:=by rcases hit with h|h|h|h|h|h|h|h <;> omega
  rwa [←id]

theorem curve_split_from_squares {p m:ℕ} (hp:p.Prime) {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]):(baseCurve ℚ).LFunction p=2*x:=by
  letI : Fact p.Prime:=⟨hp⟩
  have E:=powers_arithmetic p hp 1
  simp [tracePower,show p≠2 by omega] at E
  exact E.trans (split_trace_from_squares form rep sign)

end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex

theorem recurrence_as_gaussian_sum {a q:ℤ} {u v:ℂ} (S:u+v=a) (P:u*v=q) (n:ℕ):
    (recurrence a q n:ℂ)=∑i∈range (n+1),u^i*v^(n-i):=by
  let A:=fun k:ℕ=>(recurrence a q k:ℂ)
  have step (k:ℕ):A (k+1)=u^(k+1)+v*A k:=by
    induction k with
    | zero=>simpa [A,recurrence] using S.symm
    | succ k ih=>
      have E:A (k+2)=(a:ℂ)*A (k+1)-(q:ℂ)*A k:=by simp [A,recurrence]
      rw [E,←S,←P,ih,pow_succ u (k+1)]
      ring
  change A n=_
  induction n with
  | zero=>simp [A,recurrence]
  | succ n ih=>
    rw [step,geom_sum₂_succ_eq u v (n:=n+1),ih]
    simp

theorem curve_split_power_from_squares {p m:ℕ} (hp:p.Prime) {x y:ℤ} (form:p=4*m+1)
    (rep:(p:ℤ)=x^2+y^2) (sign:x≡1 [ZMOD 4]) (n:ℕ):
    ((baseCurve ℚ).LFunction (p^n):ℂ)=
      ∑j∈range (n+1),((x:ℂ)+y*I)^j*((x:ℂ)-y*I)^(n-j):=by
  letI : Fact p.Prime:=⟨hp⟩
  rw [powers_arithmetic p hp,tracePower,if_neg (show p≠2 by omega),pair_recurrence]
  apply recurrence_as_gaussian_sum
  · rw [split_trace_from_squares form rep sign];push_cast;ring
  · have H:(p:ℂ)=(x:ℂ)^2+(y:ℂ)^2:=by exact_mod_cast rep
    rw [Int.cast_natCast,H];linear_combination -(y:ℂ)^2*I_sq

end PowerfulEuclid.CoefficientGrowth
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

def normalized (z:GaussianInt):Prop:=z.re%4=1 ∧ z.im%2=0
instance (z:GaussianInt):Decidable (normalized z):=by unfold normalized;infer_instance

noncomputable def shell (n:ℕ):Finset GaussianInt:=
  (((Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).image
    (fun v:ℤ×ℤ=>(⟨v.1,v.2⟩:GaussianInt))).filter (fun z=>z.norm=n ∧ normalized z)

theorem norm_squares (z:GaussianInt):z.norm=z.re^2+z.im^2:=by simp [Zsqrtd.norm,pow_two]

theorem mem_shell {n:ℕ} {z:GaussianInt}:z∈shell n ↔ z.norm=n ∧ normalized z:=by
  rw [shell,mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨e,_⟩
  rw [norm_squares] at e
  have box (a b:ℤ) (E:a^2+b^2=n):a∈Icc (-(n:ℤ)) (n:ℤ):=by
    apply mem_Icc.mpr
    have p:=Int.le_self_sq a
    have q:=Int.le_self_sq (-a)
    constructor <;> nlinarith only [p,q,E,sq_nonneg b]
  exact mem_image.mpr ⟨(z.re,z.im),mem_product.mpr ⟨box z.re z.im e,box z.im z.re (by linarith only [e])⟩,rfl⟩

theorem normalized_star (z:GaussianInt):normalized (star z) ↔ normalized z:=by
  change (z.re%4=1 ∧ (-z.im)%2=0) ↔ _
  unfold normalized
  omega

theorem normalized_mul_iff {u:GaussianInt} (U:normalized u) (v:GaussianInt):
    normalized (u*v) ↔ normalized v:=by
  obtain ⟨re_,im_⟩:=U
  let a:=u.re/4;let b:=u.im/2
  have A:u.re=4*a+1:=by dsimp [a];omega
  have B:u.im=2*b:=by dsimp [b];omega
  have E:(u*v).im=2*(b*v.re+2*a*v.im)+v.im:=by
    change u.re*v.im+u.im*v.re=_
    rw [A,B];ring
  have even: (u*v).im%2=0 ↔ v.im%2=0:=by rw [E];omega
  unfold normalized
  rw [even]
  have real (H:v.im%2=0):(u*v).re%4=v.re%4:=by
    let c:=v.im/2
    have C:v.im=2*c:=by dsimp [c];omega
    have F:(u*v).re=4*(a*v.re-b*c)+v.re:=by
      change u.re*v.re+(-1)*u.im*v.im=_
      rw [A,B,C];ring
    rw [F];omega
  exact ⟨fun ⟨h,e⟩=>⟨real e ▸ h,e⟩,fun ⟨h,e⟩=>⟨(real e).symm ▸ h,e⟩⟩

theorem shell_unit : shell 1={1}:=by
  ext z
  rw [mem_shell,mem_singleton]
  constructor
  · rintro ⟨H,re_,im_⟩
    rw [norm_squares] at H
    have X:=Int.natAbs_le_self_sq z.re
    have Y:=Int.natAbs_le_self_sq z.im
    have A:-1≤z.re ∧ z.re≤1:=by have :=sq_nonneg z.im;omega
    have B:-1≤z.im ∧ z.im≤1:=by have :=sq_nonneg z.re;omega
    apply Zsqrtd.ext <;> dsimp <;> omega
  · rintro rfl;decide

theorem shell_even {n:ℕ} (h:Even n):shell n=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hit
  obtain ⟨E,R,I⟩:=mem_shell.mp hit
  have r:z.re%2=1:=by omega
  rw [norm_squares] at E
  have T:=congrArg (fun a:ℤ=>a%2) E
  change (z.re^2+z.im^2)%2=(n:ℤ)%2 at T
  rw [Int.add_emod,pow_two,pow_two,Int.mul_emod z.re z.re,Int.mul_emod z.im z.im,r,I] at T
  obtain ⟨k,K⟩:=h
  omega

noncomputable def coefficient (n:ℕ):GaussianInt:=∑z∈shell n,z
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

theorem prime_of_norm {α:GaussianInt} {p:ℕ} (hp:p.Prime) (h:α.norm=p):Prime α:=by
  apply irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro unit
    have eq:α.norm=1:=(Zsqrtd.norm_eq_one_iff' (by decide) _).mpr unit
    have two:=hp.two_le
    omega
  · intro a b E
    have prod:a.norm.natAbs*b.norm.natAbs=p:=by
      rw [←Int.natAbs_mul,←Zsqrtd.norm_mul,←E,h];simp
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs,prod.symm⟩ with small|large
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp small)
    · rw [large] at prod
      have one:b.norm.natAbs=1:=by simpa using Nat.eq_of_mul_eq_mul_left hp.pos (show p*b.norm.natAbs=p*1 by simpa using prod)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp one)

noncomputable def scaled (α:GaussianInt) (s:Finset GaussianInt):Finset GaussianInt:=s.image (α*·)

theorem mem_scaled_shell {α z:GaussianInt} {q n:ℕ} (Q:0<q) (H:α∈shell q):
    z∈scaled α (shell n) ↔ z∈shell (q*n) ∧ α∣z:=by
  obtain ⟨A,U⟩:=mem_shell.mp H
  constructor
  · rintro mem
    obtain ⟨v,V,rfl⟩:=mem_image.mp mem
    obtain ⟨E,F⟩:=mem_shell.mp V
    exact ⟨mem_shell.mpr ⟨by rw [Zsqrtd.norm_mul,A,E,Nat.cast_mul],(normalized_mul_iff U v).mpr F⟩,dvd_mul_right _ _⟩
  · rintro ⟨hit,v,rfl⟩
    obtain ⟨E,F⟩:=mem_shell.mp hit
    rw [Zsqrtd.norm_mul,A,Nat.cast_mul] at E
    have nz:(q:ℤ)≠0:=by exact_mod_cast Q.ne'
    exact mem_image.mpr ⟨v,mem_shell.mpr ⟨mul_left_cancel₀ nz E,(normalized_mul_iff U v).mp F⟩,rfl⟩

theorem star_mem_shell {α:GaussianInt} {n:ℕ} : star α∈shell n ↔ α∈shell n:=by
  simp only [mem_shell,Zsqrtd.norm_conj,normalized_star]

theorem product_star {α:GaussianInt} {n:ℕ} (H:α∈shell n):α*star α=(n:GaussianInt):=by
  rw [←Zsqrtd.norm_eq_mul_conj,(mem_shell.mp H).1];simp

theorem split_shell_union {α:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (n:ℕ):
    shell (p*n)=scaled α (shell n) ∪ scaled (star α) (shell n):=by
  ext z
  rw [mem_union,mem_scaled_shell hp.pos H,mem_scaled_shell hp.pos (star_mem_shell.mpr H)]
  constructor
  · intro Z
    have D:α∣(p:GaussianInt):=⟨_,(product_star H).symm⟩
    have d:(p:GaussianInt)∣z*star z:=by rw [product_star Z,Nat.cast_mul];exact dvd_mul_right _ _
    rcases (prime_of_norm hp (mem_shell.mp H).1).dvd_or_dvd (D.trans d) with dz|ds
    · exact Or.inl ⟨Z,dz⟩
    · obtain ⟨v,E⟩:=ds
      exact Or.inr ⟨Z,star v,by simpa [mul_comm] using congrArg star E⟩
  · rintro (⟨Z,_⟩|⟨Z,_⟩) <;> exact Z

theorem star_not_dvd {α:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (im:α.im≠0):¬α∣star α:=by
  rintro ⟨v,V⟩
  have U:=star_mem_shell.mpr H
  have Hit:star α∈shell (p*1):=by simpa using U
  have I:star α∈scaled α (shell 1):=(mem_scaled_shell hp.pos H).mpr ⟨Hit,⟨v,V⟩⟩
  rw [shell_unit] at I
  obtain ⟨w,W,eq⟩:=mem_image.mp I
  have one:=mem_singleton.mp W
  rw [one,mul_one] at eq
  have same:=congrArg Zsqrtd.im eq
  change α.im= -α.im at same
  omega

theorem split_intersection_factor {α z:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (im:α.im≠0):
    (α∣z ∧ star α∣z) ↔ (p:GaussianInt)∣z:=by
  constructor
  · rintro ⟨A,v,rfl⟩
    obtain d|⟨w,W⟩:=(prime_of_norm hp (mem_shell.mp H).1).dvd_or_dvd A
    · exact (star_not_dvd hp H im d).elim
    · exact ⟨w,by rw [W,←product_star H];ring⟩
  · rintro ⟨w,rfl⟩
    rw [←product_star H]
    exact ⟨⟨star α*w,by ring⟩,⟨α*w,by ring⟩⟩

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset
open scoped Classical

theorem filtered_square_factor (p n:ℕ) (P:0<p) {γ:GaussianInt} (U:γ∈shell (p*p)):
    ((shell (p*n)).filter fun z=>γ∣z)=if p∣n then scaled γ (shell (n/p)) else ∅:=by
  classical
  split_ifs with divides
  · have index:p*n=p*p*(n/p):=by rw [mul_assoc,Nat.mul_div_cancel' divides]
    ext z
    rw [mem_filter,index,mem_scaled_shell (Nat.mul_pos P P) U]
  · apply eq_empty_iff_forall_notMem.mpr
    intro z H
    obtain ⟨Z,v,rfl⟩:=mem_filter.mp H
    have eq:=(mem_shell.mp Z).1
    rw [Zsqrtd.norm_mul,(mem_shell.mp U).1,Nat.cast_mul,Nat.cast_mul,mul_assoc] at eq
    have pos:(p:ℤ)≠0:=by exact_mod_cast P.ne'
    have val:=mul_left_cancel₀ pos eq
    apply divides
    refine ⟨v.norm.natAbs,?_⟩
    simpa [Int.natAbs_mul] using congrArg Int.natAbs val.symm

theorem sum_scaled {γ:GaussianInt} (N:γ≠0) (n:ℕ):
    ∑z∈scaled γ (shell n),z=γ*coefficient n:=by
  classical
  rw [scaled,sum_image]
  · simp [coefficient,mul_sum]
  · exact fun _ _ _ _ H=>mul_left_cancel₀ N H

theorem shell_nonzero {p:ℕ} {α:GaussianInt} (hp:0<p) (H:α∈shell p):α≠0:=by
  rintro rfl
  have E:=(mem_shell.mp H).1
  simp at E
  omega

noncomputable def backTerm (γ:GaussianInt) (p n:ℕ):GaussianInt:=if p∣n then γ*coefficient (n/p) else 0

theorem sum_square_factor (p n:ℕ) (P:0<p) {γ:GaussianInt} (U:γ∈shell (p*p)):
    ∑z∈((shell (p*n)).filter fun z=>γ∣z),z=backTerm γ p n:=by
  classical
  rw [filtered_square_factor p n P U]
  by_cases H:p∣n
  · simp [H,backTerm,sum_scaled (shell_nonzero (Nat.mul_pos P P) U)]
  · simp [H,backTerm]

theorem split_shell_coefficient {α:GaussianInt} {p:ℕ} (hp:p.Prime) (S:p%4=1) (H:α∈shell p)
    (im:α.im≠0) (n:ℕ):
    coefficient (p*n)=(α+star α)*coefficient n-backTerm (p:GaussianInt) p n:=by
  classical
  let A:=scaled α (shell n)
  let B:=scaled (star α) (shell n)
  have both:A∩B=(shell (p*n)).filter (fun z=>(p:GaussianInt)∣z):=by
    ext z
    simp only [A,B,mem_inter,mem_filter,mem_scaled_shell hp.pos H,mem_scaled_shell hp.pos (star_mem_shell.mpr H)]
    rw [←split_intersection_factor hp H im]
    tauto
  have U:(p:GaussianInt)∈shell (p*p):=by
    apply mem_shell.mpr
    exact ⟨by simp [Zsqrtd.norm_natCast],by change (p:ℤ)%4=1 ∧ (0:ℤ)%2=0;omega⟩
  have formula:(∑z∈A∪B,z)+(∑z∈A∩B,z)=(∑z∈A,z)+(∑z∈B,z):=sum_union_inter
  rw [both,sum_square_factor p n hp.pos U,←split_shell_union hp H n] at formula
  change _+_= (∑z∈scaled α (shell n),z)+(∑z∈scaled (star α) (shell n),z) at formula
  rw [sum_scaled (shell_nonzero hp.pos H),sum_scaled (shell_nonzero hp.pos (star_mem_shell.mpr H))] at formula
  unfold coefficient at ⊢
  rw [add_mul]
  unfold coefficient at formula
  linear_combination formula

theorem inert_shell_coefficient {p:ℕ} (hp:p.Prime) (I:p%4=3) (n:ℕ):
    coefficient (p*n)=backTerm (-(p:GaussianInt)) p n:=by
  classical
  let : Fact p.Prime:=⟨hp⟩
  have prime:=GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p I
  have U:(-(p:GaussianInt))∈shell (p*p):=by
    apply mem_shell.mpr
    exact ⟨by simp [Zsqrtd.norm_natCast],by change (-(p:ℤ))%4=1 ∧ (-(0:ℤ))%2=0;omega⟩
  have every:∀z∈shell (p*n), -(p:GaussianInt)∣z:=by
    intro z H
    have d:(p:GaussianInt)∣z*star z:=by rw [product_star H,Nat.cast_mul];exact dvd_mul_right _ _
    rcases prime.dvd_or_dvd d with left|right
    · simpa using left
    · obtain ⟨v,V⟩:=right
      have A:z=(p:GaussianInt)*star v:=by simpa [mul_comm] using congrArg star V
      exact neg_dvd.mpr ⟨_,A⟩
  have F:=sum_square_factor p n hp.pos U
  rw [filter_true_of_mem every] at F
  exact F

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

theorem odd_hecke {p:ℕ} (hp:p.Prime) (odd:p≠2) (n:ℕ):
    coefficient (p*n)=(arithmeticTrace p:GaussianInt)*coefficient n-backTerm (p:GaussianInt) p n:=by
  let : Fact p.Prime:=⟨hp⟩
  have parity:=hp.odd_of_ne_two odd
  obtain ⟨m,M⟩:=parity
  by_cases split:p%4=1
  · have form:p=4*(p/4)+1:=by omega
    obtain ⟨x,y,rep,sign,trace⟩:=split_gaussian_trace form
    let α:GaussianInt:=⟨x,y⟩
    have H:α∈shell p:=mem_shell.mpr ⟨by simpa [norm_squares,α] using rep.symm,
      sign,PowerfulEuclid.CoefficientGrowth.second_even form rep sign⟩
    have im:α.im≠0:=by intro eq;exact PowerfulEuclid.CoefficientGrowth.nonzero_second rep (by change y=0 at eq;simp [eq])
    have E:α+star α=(arithmeticTrace p:GaussianInt):=by
      rw [trace];apply Zsqrtd.ext <;> simp [α,two_mul]
    rw [split_shell_coefficient hp split H im n,E]
  · have inert:p%4=3:=by omega
    have count:=trace_character p odd
    rw [inert_character_sum p inert,add_zero] at count
    have T:arithmeticTrace p=0:=by
      have E:arithmeticTrace p=(p:ℤ)+1-affineTraceCount p:=by simp [arithmeticTrace,hp,affineTraceCount]
      rw [E,count];ring
    rw [inert_shell_coefficient hp inert,T]
    by_cases d:p∣n <;> simp [backTerm,d]

theorem odd_power_mul {p m:ℕ} (hp:p.Prime) (odd:p≠2) (cop:¬p∣m) (e:ℕ):
    coefficient (p^e*m)=(recurrence (arithmeticTrace p) p e:GaussianInt)*coefficient m:=by
  induction e using Nat.twoStepInduction with
  | zero=>simp [recurrence]
  | one=>simpa [recurrence,backTerm,cop] using odd_hecke hp odd m
  | more e ih next=>
    have idx:p^(e+2)*m=p*(p^(e+1)*m):=by ring
    have idx2:p^(e+1)*m=p*(p^e*m):=by ring
    have d:p∣p^(e+1)*m:=⟨_,idx2⟩
    have quo:(p^(e+1)*m)/p=p^e*m:=by rw [idx2,Nat.mul_div_cancel_left _ hp.pos]
    rw [idx,odd_hecke hp odd,backTerm,if_pos d,quo,next,ih,recurrence]
    push_cast
    ring

theorem lattice_coefficient (n:ℕ):coefficient n=((baseCurve ℚ).LFunction n:GaussianInt):=by
  induction n using Nat.recOnPrimePow with
  | zero=>simp [coefficient,shell_even (show Even (0:ℕ) from ⟨0,rfl⟩)]
  | one=>simp [coefficient,shell_unit,(curve_multiplicative (baseCurve ℚ)).map_one]
  | prime_pow_mul m p e hp cop positive ih=>
    by_cases two:p=2
    · subst p
      obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero positive.ne'
      have even:2∣2^(d+1)*m:=⟨2^d*m,by ring⟩
      simp [coefficient,shell_even (even_iff_two_dvd.mpr even),even_coefficients_zero even]
    · have hcop:Nat.Coprime (p^e) m:=(hp.coprime_iff_not_dvd.mpr cop).pow_left _
      rw [odd_power_mul hp two cop,ih,(curve_multiplicative (baseCurve ℚ)).map_mul_of_coprime hcop,
        powers_arithmetic p hp,tracePower,if_neg two,pair_recurrence,Int.cast_mul]

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

noncomputable def disk (N:ℕ):Finset GaussianInt:=(range (N+1)).biUnion shell

theorem mem_disk {z:GaussianInt} {N:ℕ}:z∈disk N ↔ z.norm ≤ (N:ℤ) ∧ normalized z:=by
  rw [disk,mem_biUnion]
  constructor
  · rintro ⟨i,r,S⟩
    obtain ⟨H,U⟩:=mem_shell.mp S
    have K:=mem_range.mp r
    exact ⟨by omega,U⟩
  · rintro ⟨H,U⟩
    have non:=GaussianInt.norm_nonneg z
    exact ⟨z.norm.toNat,mem_range.mpr (by omega),mem_shell.mpr ⟨by omega,U⟩⟩

theorem real_coefficient (n:ℕ):(baseCurve ℚ).LFunction n=∑z∈shell n,z.re:=by
  let proj:GaussianInt→+ℤ:={toFun:=Zsqrtd.re,map_zero':=rfl,map_add':=fun _ _=>rfl}
  have E:=congrArg proj (lattice_coefficient n)
  unfold coefficient at E
  rw [map_sum] at E
  exact E.symm

theorem weighted_disk (w:ℕ→ℤ) (N:ℕ):
    ∑n∈range (N+1),w n*(baseCurve ℚ).LFunction n=∑z∈disk N,w z.norm.toNat*z.re:=by
  classical
  have sep:Set.PairwiseDisjoint (↑(range (N+1)):Set ℕ) shell:=by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro z I J
    have A:=(mem_shell.mp I).1
    have B:=(mem_shell.mp J).1
    exact ne (by omega)
  rw [disk,sum_biUnion sep]
  apply sum_congr rfl
  intro n _
  rw [real_coefficient,mul_sum]
  apply sum_congr rfl
  intro z Z
  rw [(mem_shell.mp Z).1,Int.toNat_natCast]

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open HurwitzZeta Real Finset

def primaryPoint (v:ℤ×ℤ):GaussianInt := ⟨4*v.1+1,2*v.2⟩
def heatIndex (v:ℤ×ℤ):ℕ:=(primaryPoint v).norm.toNat
noncomputable def heatValue (t:ℝ):ℝ :=
  (4*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t/π))*evenKernel 0 (4*t/π)

theorem heat_pos {t:ℝ} (tp:0<t) : 0<heatValue t := by
  have e:=hasSum_int_evenKernel 0 (show 0<4*t/π by positivity)
  have E:0<evenKernel ((0:ℝ):UnitAddCircle) (4*t/π):=by
    rw [←e.tsum_eq]
    exact e.summable.tsum_pos (fun _=>(exp_pos _).le) 0 (exp_pos _)
  simpa [heatValue] using mul_pos (mul_pos (by norm_num : (0:ℝ)<4)
    (PowerfulEuclid.Theta.quarter_theta_pos (t:=16*t/π) (by positivity))) E

theorem lattice_heat {t:ℝ} (tp:0<t) :
    HasSum (fun v:ℤ×ℤ=>((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ))) (heatValue t) := by
  let a:=fun i:ℤ=>4*((i:ℝ)+1/4)*exp (-π*((i:ℝ)+1/4)^2*(16*t/π))
  let b:=fun j:ℤ=>exp (-π*((j:ℝ)+0)^2*(4*t/π))
  have A:HasSum a (4*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t/π)):=by
    simpa [a,mul_assoc] using (hasSum_int_oddKernel (1/4) (show 0<16*t/π by positivity)).mul_left 4
  have B:HasSum b (evenKernel 0 (4*t/π)):=by
    simpa [b] using (hasSum_int_evenKernel 0 (show 0<4*t/π by positivity))
  have all:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have V:HasSum (fun v:ℤ×ℤ=>a v.1*b v.2) (heatValue t):=by
    rw [heatValue,←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact all.hasSum
  apply V.congr_fun
  intro ⟨i,j⟩
  have idx:((heatIndex (i,j):ℕ):ℤ)=(4*i+1)^2+(2*j)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  have eq:(heatIndex (i,j):ℝ)=(4*(i:ℝ)+1)^2+(2*(j:ℝ))^2:=by exact_mod_cast idx
  simp only [primaryPoint,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,eq,a,b,add_zero]
  rw [mul_assoc,←Real.exp_add,show 4*((i:ℝ)+1/4)=4*i+1 by ring]
  congr 2
  field_simp
  ring

private def fiberShell (n:ℕ) : {w:ℤ×ℤ // heatIndex w=n} ≃ {z:GaussianInt // z∈shell n} where
  toFun w:=⟨primaryPoint w.1,mem_shell.mpr ⟨by
    have H:=Int.toNat_of_nonneg (GaussianInt.norm_nonneg (primaryPoint w.1))
    change (heatIndex w.1:ℤ)=_ at H
    rw [w.property] at H;exact H.symm,by dsimp [normalized,primaryPoint];omega⟩⟩
  invFun z:=⟨((z.val.re-1)/4,z.val.im/2),by
    obtain ⟨E,L,R⟩:=mem_shell.mp z.property
    have P:primaryPoint ((z.val.re-1)/4,z.val.im/2)=z.val:=by
      apply Zsqrtd.ext <;> dsimp only [primaryPoint] <;> omega
    simp [heatIndex,P,E]⟩
  left_inv w:=by apply Subtype.ext;apply Prod.ext <;> dsimp only [primaryPoint] <;> omega
  right_inv z:=by
    obtain ⟨_,L,R⟩:=mem_shell.mp z.property
    apply Subtype.ext;apply Zsqrtd.ext <;> dsimp only [primaryPoint] <;> omega

theorem curve_heat {t:ℝ} (tp:0<t) :
    HasSum (fun n:ℕ=>((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n)) (heatValue t) := by
  classical
  apply ((lattice_heat tp).tsum_fiberwise heatIndex).congr_fun
  intro n
  let g:=fun z:{z:GaussianInt // z∈shell n}=>(z.val.re:ℝ)*exp (-t*n)
  have eq:(∑' w:{w:ℤ×ℤ // heatIndex w=n},((primaryPoint w.val).re:ℝ)*exp (-t*(heatIndex w.val:ℝ)))=
      ∑' z:{z:GaussianInt // z∈shell n},g z:=by
    rw [←(fiberShell n).tsum_eq g]
    apply tsum_congr
    intro w
    change _ = ((primaryPoint w.val).re:ℝ)*exp (-t*(n:ℝ))
    rw [w.property]
  change _ = ∑' w:{w:ℤ×ℤ // heatIndex w=n},((primaryPoint w.val).re:ℝ)*exp (-t*(heatIndex w.val:ℝ))
  rw [eq,tsum_fintype,real_coefficient,Int.cast_sum]
  simp [g,←sum_mul]
  exact (Finset.sum_attach _ _).symm

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set

noncomputable def heatCoeff (n:ℕ):ℝ:=((baseCurve ℚ).LFunction n:ℝ)
noncomputable def heatPrimitive (t:ℝ):ℝ:=∑'n:ℕ,(heatCoeff n/n)*exp (-t*n)

private theorem envelope (n:ℕ) {s t:ℝ} (st:s≤t):
    ‖(heatCoeff n/n)*exp (-t*n)‖≤‖heatCoeff n*exp (-s*n)‖:=by
  by_cases z:n=0
  · simp [z]
  have N:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  simp only [norm_mul,Real.norm_eq_abs,abs_div,Nat.abs_cast,abs_of_pos (exp_pos _)]
  apply mul_le_mul _ (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right st (Nat.cast_nonneg (α:=ℝ) n)])) (exp_pos _).le (abs_nonneg _)
  exact div_le_self (abs_nonneg _) N

private theorem summable_primitive {t:ℝ} (tp:0<t):
    Summable (fun n:ℕ=>(heatCoeff n/n)*exp (-t*n)) :=
  (curve_heat tp).summable.norm.of_norm_bounded (fun n=>envelope n (le_refl t))

theorem primitive_derivative {t:ℝ} (tp:0<t) :
    HasDerivAt heatPrimitive (-heatValue t) t:=by
  let g:=fun (n:ℕ) (s:ℝ)=>(heatCoeff n/n)*exp (-s*n)
  let d:=fun (n:ℕ) (s:ℝ)=> -(heatCoeff n*exp (-s*n))
  have deriv (n:ℕ) (s:ℝ) (_:s∈Ioi (t/2)):HasDerivAt (g n) (d n s) s:=by
    by_cases z:n=0
    · subst n;simp [g,d,heatCoeff];exact hasDerivAt_const _ _
    · have v:=(((hasDerivAt_id s).neg.mul_const (n:ℝ)).exp).const_mul (heatCoeff n/n)
      have eq:(heatCoeff n/n)*(exp (-s*n)*(-1*(n:ℝ)))= -(heatCoeff n*exp (-s*n)):=by
        field_simp
      change HasDerivAt (fun y:ℝ=>heatCoeff n/n*exp (-y*n)) (-(heatCoeff n*exp (-s*n))) s
      rw [←eq]
      exact v
  have bd (n:ℕ) (s:ℝ) (w:s∈Ioi (t/2)):
      ‖d n s‖≤‖heatCoeff n*exp (-(t/2)*n)‖:=by
    simp only [d,norm_neg,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg (α:=ℝ) n)])) (abs_nonneg _)
  have bound:= (curve_heat (show 0<t/2 by linarith)).summable.norm
  have H:=hasDerivAt_tsum_of_isPreconnected bound isOpen_Ioi (convex_Ioi _).isPreconnected deriv bd
    (y₀:=t) (show t∈Ioi (t/2) by simp only [mem_Ioi];linarith) (summable_primitive tp) (y:=t) (by simp only [mem_Ioi];linarith)
  have sum:(∑'n,d n t)= -heatValue t:=by rw [←(curve_heat tp).tsum_eq,←tsum_neg];rfl
  rwa [sum] at H

theorem primitive_decreasing : StrictAntiOn heatPrimitive (Ioi 0):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun t tp=>(primitive_derivative tp).continuousAt.continuousWithinAt
  · intro t tp
    rw [interior_Ioi] at tp
    rw [(primitive_derivative tp).deriv]
    exact neg_neg_of_pos (heat_pos tp)

theorem primitive_zero_at_infinity:Tendsto heatPrimitive atTop (𝓝 0):=by
  let v:=fun (t:ℝ) (n:ℕ)=>(heatCoeff n/n)*exp (-t*n)
  have each (n:ℕ):Tendsto (fun t=>v t n) atTop (𝓝 (0:ℝ)):=by
    by_cases z:n=0
    · simp [z,v]
    · have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have inf:Tendsto (fun t:ℝ=> -(t*(n:ℝ))) atTop atBot:=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const N)
      simpa only [v,neg_mul,mul_zero,Function.comp_def] using
        (tendsto_exp_atBot.comp inf).const_mul (heatCoeff n/n)
  have bd:∀ᶠ t:ℝ in atTop,∀n:ℕ,‖v t n‖≤‖heatCoeff n*exp (-(1:ℝ)*n)‖:=
    (eventually_ge_atTop 1).mono fun t ht n=>envelope n ht
  change Tendsto (fun t=>∑'n,v t n) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (curve_heat (by norm_num : (0:ℝ)<1)).summable.norm each bd

theorem primitive_pos {t:ℝ} (tp:0<t):0<heatPrimitive t:=by
  have bound:0≤heatPrimitive (t+1):=le_of_tendsto primitive_zero_at_infinity
    ((eventually_gt_atTop (t+1)).mono (fun s hs=>(primitive_decreasing (by linarith : 0<t+1) (by linarith : 0<s) hs).le))
  exact bound.trans_lt (primitive_decreasing tp (by linarith : 0<t+1) (by linarith))
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Filter Topology Finset

theorem quarter_sine_identity {t:ℝ} (tp:0<t) :
    sinKernel ((1/4:ℝ):UnitAddCircle) t=8*oddKernel ((1/4:ℝ):UnitAddCircle) (16*t) := by
  let a:=fun n:ℕ=>2*(n:ℝ)*Real.sin (2*π*(1/4)*(n:ℝ))*exp (-π*(n:ℝ)^2*t)
  let b:=fun n:ℕ=>((n:ℝ)+1/4)*exp (-π*((n:ℝ)+1/4)^2*(16*t))+
      (-((n:ℝ)+1)+1/4)*exp (-π*(-((n:ℝ)+1)+1/4)^2*(16*t))
  have A:HasSum a (sinKernel ((1/4:ℝ):UnitAddCircle) t):=hasSum_nat_sinKernel _ tp
  have B:HasSum b (oddKernel ((1/4:ℝ):UnitAddCircle) (16*t)):=by
    simpa [b] using (hasSum_int_oddKernel (1/4) (show 0<16*t by positivity)).nat_add_neg_add_one
  have phase (k j:ℕ):Real.sin (2*π*(1/4)*((4*k+j:ℕ):ℝ))=Real.sin ((j:ℝ)*(π/2)):=by
    push_cast
    rw [show 2*π*(1/4)*(4*(k:ℝ)+j)=(j:ℝ)*(π/2)+(k:ℝ)*(2*π) by ring,Real.sin_add_nat_mul_two_pi]
  have blocks (n:ℕ):(∑j∈range (4*n),a j)=8*∑k∈range n,b k:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Nat.mul_succ,sum_range_add,ih,Finset.sum_range_succ b n,mul_add]
      congr 1
      have three:Real.sin ((3:ℝ)*(π/2))= -1:=by rw [show 3*(π/2)=π/2+π by ring,Real.sin_add_pi,Real.sin_pi_div_two]
      simp only [sum_range_succ,sum_range_zero,zero_add,a,phase]
      norm_num [three,show (2:ℝ)*(π/2)=π by ring,b]
      ring_nf
  have inf:Tendsto (fun k:ℕ=>4*k) atTop atTop:=tendsto_atTop_mono (f:=id) (fun k=>by dsimp;omega) tendsto_id
  exact tendsto_nhds_unique ((A.tendsto_sum_nat.comp inf).congr blocks) (B.tendsto_sum_nat.const_mul 8)

end PowerfulEuclid.Theta

namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real HurwitzZeta

noncomputable def centralScale:ℝ:=π/4
theorem centralScale_pos:0<centralScale:=by unfold centralScale;positivity

theorem curve_heat_fricke {t:ℝ} (tp:0<t) :
    heatValue t=(centralScale/t)^2*heatValue (centralScale^2/t) := by
  let x:=4*t/π
  have xp:0<x:=by dsimp [x];positivity
  have ox:16*t/π=4*x:=by dsimp [x];ring
  have dualO:16*(centralScale^2/t)/π=16/(4*x):=by dsimp [centralScale,x];field_simp
  have dualE:4*(centralScale^2/t)/π=1/x:=by dsimp [centralScale,x];field_simp
  have scale:centralScale/t=1/x:=by dsimp [centralScale,x];field_simp
  rw [heatValue,ox,oddKernel_functional_equation,evenKernel_functional_equation,
    PowerfulEuclid.Theta.quarter_sine_identity (by positivity : 0<1/(4*x)),←evenKernel_eq_cosKernel_of_zero,
    heatValue,dualO,dualE,scale,show 16*(1/(4*x))=16/(4*x) by ring]
  let A:=oddKernel ((1/4:ℝ):UnitAddCircle) (16/(4*x))
  let B:=evenKernel 0 (1/x)
  change 4*(1/(4*x)^(3/2:ℝ)*(8*A))*(1/x^(1/2:ℝ)*B)=(1/x)^2*(4*A*B)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) xp.le]
  have four:(4:ℝ)^(3/2:ℝ)=8:=by norm_num [Real.rpow_div_two_eq_sqrt]
  rw [four]
  have powers:x^(3/2:ℝ)*x^(1/2:ℝ)=x^2:=by
    rw [←Real.rpow_add xp];norm_num
  have h1:0<x^(3/2:ℝ):=Real.rpow_pos_of_pos xp _
  have h2:0<x^(1/2:ℝ):=Real.rpow_pos_of_pos xp _
  calc
    _ = 4*A*B/(x^(3/2:ℝ)*x^(1/2:ℝ)) := by ring
    _ = _ := by rw [powers];ring

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set

noncomputable def basePeriod:ℝ:=2*heatPrimitive centralScale
theorem basePeriod_pos:0<basePeriod:=mul_pos (by norm_num) (primitive_pos centralScale_pos)

theorem primitive_reflection {t:ℝ} (tp:0<t):
    heatPrimitive t+heatPrimitive (centralScale^2/t)=basePeriod := by
  let F:=fun x:ℝ=>heatPrimitive x+heatPrimitive (centralScale^2/x)
  have flat (x:ℝ) (xp:0<x):HasDerivAt F 0 x:=by
    have h:=((hasDerivAt_const x (centralScale^2)).div (hasDerivAt_id x) xp.ne')
    have inv:HasDerivAt (fun x:ℝ=>centralScale^2/x) (-(centralScale/x)^2) x:=by
      simpa [Pi.div_def,div_pow,neg_div] using h
    have C:0<centralScale^2/x:=div_pos (sq_pos_of_pos centralScale_pos) xp
    have D:=(primitive_derivative xp).add ((primitive_derivative C).comp x inv)
    have E: -heatValue x+(-heatValue (centralScale^2/x))*(-(centralScale/x)^2)=0:=by
      rw [curve_heat_fricke xp];ring
    rw [←E];exact D
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) tp centralScale_pos
  change F t=basePeriod
  rw [con]
  dsimp [F,basePeriod]
  rw [show centralScale^2/centralScale=centralScale by field_simp [centralScale_pos.ne']]
  ring

theorem base_period_at_zero:Tendsto heatPrimitive (𝓝[>] 0) (𝓝 basePeriod):=by
  have inf:Tendsto (fun x:ℝ=>centralScale^2/x) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos centralScale_pos))
  have constant:Tendsto (fun _:ℝ=>basePeriod) (𝓝[>] 0) (𝓝 basePeriod):=tendsto_const_nhds
  have H:=constant.sub (primitive_zero_at_infinity.comp inf)
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change basePeriod-heatPrimitive (centralScale^2/x)=heatPrimitive x
  linarith only [primitive_reflection hx]

theorem positive_base_radial :
    Tendsto (fun m:ℕ=>∑'n:ℕ,(heatCoeff n/n)*((m:ℝ)/(m+1))^n) atTop (𝓝 basePeriod):=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝 1):=tendsto_natCast_div_add_atTop (1:ℝ)
  have S:Tendsto (fun m=> -log (r m)) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,Real.log_one,neg_zero] using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp R).neg
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have rp:0<r m:=by dsimp [r];positivity
      have lt:r m<1:=(div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
      exact neg_pos.mpr (Real.log_neg rp lt)
  apply (base_period_at_zero.comp S).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply tsum_congr;intro n
  have rp:0<r m:=by dsimp [r];positivity
  change (heatCoeff n/n)*exp (-(-log (r m))*(n:ℝ))=(heatCoeff n/n)*(r m)^n
  rw [neg_neg,mul_comm (log (r m)),Real.exp_nat_mul,Real.exp_log rp]

theorem base_period_unique {s:ℝ}
    (H:Tendsto (fun N:ℕ=>∑n∈Finset.range N,heatCoeff n/n) atTop (𝓝 s)):s=basePeriod:=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall fun m=>?_⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  exact tendsto_nhds_unique ((Real.tendsto_tsum_powerSeries_nhdsWithin_lt H).comp R) positive_base_radial
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
noncomputable def seriesTerm (n:ℕ):ℂ:=((baseCurve ℚ).LFunction n:ℂ)/(n:ℂ)
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.Theta
open Real HurwitzZeta Asymptotics Filter Topology Set

theorem odd_at_zero (a:UnitAddCircle) (r:ℝ):
    oddKernel a =O[𝓝[>] 0] (fun x:ℝ=>x^r):=by
  have H:=(isStrong_hurwitzOddFEPair a).hf_zero r
  change (fun x:ℝ=>((oddKernel a x:ℝ):ℂ)) =O[𝓝[>] 0] (fun x:ℝ=>x^r) at H
  simpa only [Complex.isBigO_ofReal_left] using H

theorem cos_at_infinity (a:UnitAddCircle):Tendsto (cosKernel a) atTop (𝓝 1):=by
  obtain ⟨p,P,H⟩:=isBigO_atTop_cosKernel_sub a
  have T:Tendsto (fun x:ℝ=>exp (-p*x)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop P)
  have K:=H.trans_tendsto T
  have one:Tendsto (fun _:ℝ=>1) atTop (𝓝 (1:ℝ)):=tendsto_const_nhds
  simpa using K.add one

theorem even_at_zero (a:UnitAddCircle):
    evenKernel a =O[𝓝[>] 0] (fun x:ℝ=>x^(-(1/2:ℝ))):=by
  have A:=isBigO_const_of_tendsto ((cos_at_infinity a).comp tendsto_inv_nhdsGT_zero) (one_ne_zero: (1:ℝ)≠0)
  have H:=(isBigO_refl (fun x:ℝ=>x^(-(1/2:ℝ))) (𝓝[>] 0)).mul A
  apply H.congr' _ _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change x^(-(1/2:ℝ))*cosKernel a x⁻¹=evenKernel a x
    rw [evenKernel_functional_equation,Real.rpow_neg (le_of_lt hx),one_div,one_div]
    rw [one_div]
  · filter_upwards with x;simp

theorem shifted_heat_rapid (a b:UnitAddCircle) (k:ℝ):
    (fun x:ℝ=>oddKernel a x*evenKernel b x) =O[𝓝[>] 0] (fun x:ℝ=>x^k):=by
  apply ((odd_at_zero a (k+1/2)).mul (even_at_zero b)).congr' (EventuallyEq.rfl) _
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x^(k+1/2:ℝ)*x^(-(1/2:ℝ))=x^k
  rw [←Real.rpow_add hx,add_neg_cancel_right]

theorem shifted_heat_zero (a b:UnitAddCircle) :
    Tendsto (fun x:ℝ=>oddKernel a x*evenKernel b x) (𝓝[>] 0) (𝓝 0):=by
  apply (shifted_heat_rapid a b 1).trans_tendsto
  simp only [Real.rpow_one]
  change Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
  exact tendsto_id.mono_left nhdsWithin_le_nhds

end PowerfulEuclid.Theta
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real HurwitzZeta Finset Filter Topology Set

noncomputable def translatedHeat (L u v t:ℝ):ℝ:=
  L*oddKernel ((u/L:ℝ):UnitAddCircle) (L^2*t/π) * evenKernel ((v/L:ℝ):UnitAddCircle) (L^2*t/π)

theorem translated_heat_sum {L t:ℝ} (lp:0<L) (tp:0<t) (u v:ℝ):
    HasSum (fun z:ℤ×ℤ=>(L*(z.1:ℝ)+u)*exp (-t*((L*(z.1:ℝ)+u)^2+(L*(z.2:ℝ)+v)^2))) (translatedHeat L u v t):=by
  let X:=L^2*t/π
  have xp:0<X:=by dsimp [X];positivity
  let a:=fun i:ℤ=>L*((i:ℝ)+u/L)*exp (-π*((i:ℝ)+u/L)^2*X)
  let b:=fun j:ℤ=>exp (-π*((j:ℝ)+v/L)^2*X)
  have A:HasSum a (L*oddKernel ((u/L:ℝ):UnitAddCircle) X):=by
    simpa [a,mul_assoc] using (hasSum_int_oddKernel (u/L) xp).mul_left L
  have B:HasSum b (evenKernel ((v/L:ℝ):UnitAddCircle) X):=hasSum_int_evenKernel _ xp
  have both:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have AB:HasSum (fun z:ℤ×ℤ=>a z.1*b z.2) (translatedHeat L u v t):=by
    change HasSum _ ((L*oddKernel _ X)*evenKernel _ X)
    rw [←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact both.hasSum
  apply AB.congr_fun
  intro z
  dsimp only [a,b]
  rw [mul_assoc,←Real.exp_add,show L*((z.1:ℝ)+u/L)=L*(z.1:ℝ)+u by field_simp <;> ring]
  congr 2
  dsimp [X]
  field_simp
  ring

theorem translated_heat_zero {L:ℝ} (lp:0<L) (u v:ℝ) :
    Tendsto (translatedHeat L u v) (𝓝[>] 0) (𝓝 0):=by
  have scale:Tendsto (fun t:ℝ=>L^2*t/π) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have H:Tendsto (fun t:ℝ=>t) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (H.const_mul (L^2)).div_const π
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0<L^2*t/π
      exact div_pos (mul_pos (sq_pos_of_pos lp) ht) pi_pos
  have Z:=((PowerfulEuclid.Theta.shifted_heat_zero ((u/L:ℝ):UnitAddCircle) ((v/L:ℝ):UnitAddCircle)).comp scale).const_mul L
  change Tendsto (fun t=>L*oddKernel _ (L^2*t/π)*evenKernel _ (L^2*t/π)) _ _
  simpa only [Function.comp_def,mul_assoc,mul_zero] using Z

abbrev HeatClasses (b:ℕ):=Fin b × Fin (2*b)
def cosetEquiv (b:ℕ) [NeZero b] : (ℤ×ℤ) ≃ (ℤ×ℤ) × HeatClasses b:=
  ((Int.divModEquiv b).prodCongr (Int.divModEquiv (2*b))).trans (Equiv.prodProdProdComm _ _ _ _)

def classX {b:ℕ} (r:HeatClasses b):ℤ:=4*(r.1.val:ℤ)+1
def classY {b:ℕ} (r:HeatClasses b):ℤ:=2*(r.2.val:ℤ)
def classIndex {b:ℕ} (r:HeatClasses b):ZMod b:=((classX r)^2+(classY r)^2:ℤ)
noncomputable def classHeat {b:ℕ} (r:HeatClasses b) (t:ℝ):ℝ:=
    translatedHeat (4*(b:ℝ)) (classX r) (classY r) t

theorem coset_coordinates (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ) :
    let w:=primaryPoint ((cosetEquiv b).symm (z,r))
    w.re=4*(b:ℤ)*z.1+classX r ∧ w.im=4*(b:ℤ)*z.2+classY r:=by
  change 4*(z.1*(b:ℤ)+(r.1.val:ℤ))+1=4*(b:ℤ)*z.1+(4*(r.1.val:ℤ)+1) ∧
    2*(z.2*((2*b:ℕ):ℤ)+(r.2.val:ℤ))=4*(b:ℤ)*z.2+2*(r.2.val:ℤ)
  push_cast
  constructor <;> ring

theorem coset_index (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):
    ((heatIndex ((cosetEquiv b).symm (z,r))):ZMod b)=classIndex r:=by
  let v:=(cosetEquiv b).symm (z,r)
  obtain ⟨X,Y⟩:=coset_coordinates b r z
  have N:((heatIndex v:ℕ):ℤ)=((primaryPoint v).re)^2+((primaryPoint v).im)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  change (primaryPoint v).re=_ at X
  change (primaryPoint v).im=_ at Y
  have A:=congrArg (fun k:ℤ=>(k:ZMod b)) (N.trans (by rw [X,Y]))
  push_cast at A
  simpa [classIndex] using A

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology

noncomputable def weightedPoint {b:ℕ} (w:ZMod b→ℂ) (t:ℝ) (v:ℤ×ℤ):ℂ:=
  w (heatIndex v:ZMod b)*(((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ)):ℝ)

noncomputable def periodicHeat {b:ℕ} (w:ZMod b→ℂ) (t:ℝ):ℂ:=
  ∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ)

theorem weighted_summable {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    Summable (weightedPoint w t):=by
  let C:=∑j:ZMod b,‖w j‖
  have bnd (j:ZMod b):‖w j‖≤C:=single_le_sum (fun k _=>norm_nonneg (w k)) (mem_univ j)
  apply ((lattice_heat tp).summable.norm.mul_left C).of_norm_bounded
  intro v
  unfold weightedPoint
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (bnd _) (norm_nonneg _)

theorem point_coset_sum {b:ℕ} [NeZero b] (w:ZMod b→ℂ) (r:HeatClasses b) {t:ℝ} (tp:0<t):
    HasSum (fun z:ℤ×ℤ=>weightedPoint w t ((cosetEquiv b).symm (z,r))) (w (classIndex r)*(classHeat r t:ℂ)):=by
  have lp:0<(4:ℝ)*b:=by exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos b)
  have T:=translated_heat_sum lp tp (classX r) (classY r)
  have U:= (Complex.ofRealCLM.hasSum T).mul_left (w (classIndex r))
  apply U.congr_fun
  intro z
  let v:=(cosetEquiv b).symm (z,r)
  obtain ⟨X,Y⟩:=coset_coordinates b r z
  change (primaryPoint v).re=_ at X
  change (primaryPoint v).im=_ at Y
  have A:((primaryPoint v).re:ℝ)=4*(b:ℝ)*(z.1:ℝ)+(classX r:ℝ):=by exact_mod_cast X
  have N:((heatIndex v:ℕ):ℤ)=((primaryPoint v).re)^2+((primaryPoint v).im)^2:=
    (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
  rw [X,Y] at N
  have E:(heatIndex v:ℝ)=(4*(b:ℝ)*(z.1:ℝ)+(classX r:ℝ))^2+(4*(b:ℝ)*(z.2:ℝ)+(classY r:ℝ))^2:=by exact_mod_cast N
  change w (heatIndex v:ZMod b)*(((primaryPoint v).re:ℝ)*exp (-t*(heatIndex v:ℝ)):ℝ)=_
  rw [show (heatIndex v:ZMod b)=classIndex r from coset_index b r z,E,A]
  rfl

theorem periodic_point_heat {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasSum (weightedPoint w t) (periodicHeat w t):=by
  let e:=((Equiv.prodComm (HeatClasses b) (ℤ×ℤ)).trans (cosetEquiv b).symm)
  let g:HeatClasses b × (ℤ×ℤ)→ℂ:=(weightedPoint w t) ∘ e
  have sum:Summable g:=e.summable_iff.mpr (weighted_summable w tp)
  have h (r:HeatClasses b):HasSum (fun z=>g (r,z)) (w (classIndex r)*(classHeat r t:ℂ)):=point_coset_sum w r tp
  apply e.hasSum_iff.mp
  have val:=sum.tsum_prod' (fun r=>(h r).summable)
  simp only [(h _).tsum_eq,tsum_fintype] at val
  change HasSum g (∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ))
  rw [←val];exact sum.hasSum

theorem periodic_curve_heat {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasSum (fun n:ℕ=>w (n:ZMod b)*(((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n):ℝ)) (periodicHeat w t):=by
  apply ((periodic_point_heat w tp).tsum_fiberwise heatIndex).congr_fun
  intro n
  let g:=fun v:{v:ℤ×ℤ // heatIndex v=n}=>((primaryPoint v.val).re:ℝ)*exp (-t*n)
  have raw:(∑'v:{v:ℤ×ℤ // heatIndex v=n},g v)=((baseCurve ℚ).LFunction n:ℝ)*exp (-t*n):=by
    let k:=fun z:{z:GaussianInt // z∈shell n}=>(z.val.re:ℝ)*exp (-t*n)
    change (∑'v:{v:ℤ×ℤ // heatIndex v=n},k (PowerfulEuclid.CoefficientGrowth.GaussianShells.fiberShell n v))=_
    rw [(PowerfulEuclid.CoefficientGrowth.GaussianShells.fiberShell n).tsum_eq k,tsum_fintype,real_coefficient,Int.cast_sum]
    simp [k,←sum_mul]
    exact Finset.sum_attach (shell n) (fun z=>z.toComplex.re)
  change _ = ∑'v:{v:ℤ×ℤ // heatIndex v=n},weightedPoint w t v.val
  simp only [weightedPoint]
  rw [←raw,Complex.ofReal_tsum,←tsum_mul_left]
  apply tsum_congr;intro v
  dsimp only [g];rw [v.property]

theorem periodic_heat_zero {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicHeat w) (𝓝[>] 0) (𝓝 0):=by
  have lp:0<(4:ℝ)*b:=by exact mul_pos (by norm_num) (by exact_mod_cast NeZero.pos b)
  have T (r:HeatClasses b):Tendsto (fun t=>w (classIndex r)*(classHeat r t:ℂ)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero,mul_zero,Function.comp_def,classHeat] using
      ((Complex.continuous_ofReal.tendsto _).comp (translated_heat_zero lp (classX r) (classY r))).const_mul (w (classIndex r))
  change Tendsto (fun t=>∑r:HeatClasses b,w (classIndex r)*(classHeat r t:ℂ)) _ _
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s:=Finset.univ) (fun r _=>T r)
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology Set

noncomputable def periodicPrimitive {b:ℕ} (w:ZMod b→ℂ) (t:ℝ):ℂ:=
  ∑'n:ℕ,w (n:ZMod b)*((heatCoeff n/n)*exp (-t*n):ℝ)

private theorem summand_derivative (n:ℕ) (t:ℝ):
    HasDerivAt (fun y:ℝ=>(heatCoeff n/n)*exp (-y*n)) (-(heatCoeff n*exp (-t*n))) t:=by
  by_cases z:n=0
  · subst n;simp [heatCoeff];exact hasDerivAt_const _ _
  have D:=(((hasDerivAt_id t).neg.mul_const (n:ℝ)).exp).const_mul (heatCoeff n/n)
  have eq:(heatCoeff n/n)*(exp (-t*n)*(-1*(n:ℝ)))= -(heatCoeff n*exp (-t*n)):=by field_simp
  rw [←eq];exact D

theorem periodic_primitive_derivative {b:ℕ} [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    HasDerivAt (periodicPrimitive w) (-(periodicHeat w t)) t:=by
  let C:=∑j:ZMod b,‖w j‖
  have boundW (j:ZMod b):‖w j‖≤C:=single_le_sum (fun k _=>norm_nonneg (w k)) (mem_univ j)
  let g:=fun (n:ℕ) (s:ℝ)=>w (n:ZMod b)*((heatCoeff n/n)*exp (-s*n):ℝ)
  let d:=fun (n:ℕ) (s:ℝ)=>w (n:ZMod b)*((-(heatCoeff n*exp (-s*n))):ℝ)
  have der (n:ℕ) (s:ℝ) (_:s∈Ioi (t/2)):HasDerivAt (g n) (d n s) s:=
    (summand_derivative n s).ofReal_comp.const_mul (w (n:ZMod b))
  have bd (n:ℕ) (s:ℝ) (h:s∈Ioi (t/2)):
      ‖d n s‖≤C*‖heatCoeff n*exp (-(t/2)*n)‖:=by
    dsimp only [d]
    rw [norm_mul,Complex.norm_real,norm_neg]
    apply mul_le_mul (boundW _) _ (norm_nonneg _) ((norm_nonneg (w (n:ZMod b))).trans (boundW (n:ZMod b)))
    simp only [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) n)])) (abs_nonneg _)
  have bound:=((curve_heat (show 0<t/2 by linarith)).summable.norm).mul_left C
  have at_t:Summable (fun n=>g n t):=by
    apply bound.of_norm_bounded
    intro n
    dsimp only [g];rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (boundW _) (PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope n (by linarith : t/2≤t)) (norm_nonneg _) ((norm_nonneg (w (n:ZMod b))).trans (boundW (n:ZMod b)))
  have H:=hasDerivAt_tsum_of_isPreconnected bound isOpen_Ioi (convex_Ioi _).isPreconnected der bd
    (y₀:=t) (show t∈Ioi (t/2) by simp only [Set.mem_Ioi];linarith) at_t (y:=t) (by simp only [Set.mem_Ioi];linarith)
  have sum:(∑'n,d n t)= -periodicHeat w t:=by
    rw [←(periodic_curve_heat w tp).tsum_eq,←tsum_neg]
    apply tsum_congr;intro n;simp [heatCoeff,d]
  rwa [sum] at H

theorem finite_boundary_of_small_derivative {P H:ℝ→ℂ}
    (der:∀t:ℝ,0<t → HasDerivAt P (H t) t)
    (zero:Tendsto H (𝓝[>] 0) (𝓝 0)):∃L:ℂ,Tendsto P (𝓝[>] 0) (𝓝 L):=by
  have bound:∀ᶠ t in 𝓝[>] (0:ℝ),‖H t‖<1:=zero.norm.eventually_lt_const (by norm_num)
  obtain ⟨a,ap,near⟩:=(nhdsGT_basis (0:ℝ)).mem_iff.mp bound
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,fun ε ep=>?_⟩
  let b:=min a ε
  have bp:0<b:=lt_min ap ep
  refine ⟨P '' Ioo 0 b,Filter.image_mem_map (Ioo_mem_nhdsGT bp),?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have D (t:ℝ) (ht:t∈Ioo 0 a):DifferentiableAt ℝ P t:=(der t ht.1).differentiableAt
  have B (t:ℝ) (ht:t∈Ioo 0 a):‖deriv P t‖≤1:=by rw [(der t ht.1).deriv];exact (near ht).le
  have H0:‖P x-P y‖≤1*‖x-y‖:= (convex_Ioo (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le D B
    ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩ ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  rw [dist_eq_norm,one_mul,Real.norm_eq_abs] at *
  exact H0.trans_lt (abs_lt.mpr ⟨by linarith only [hx.1,hy.2,min_le_right a ε],by linarith only [hy.1,hx.2,min_le_right a ε]⟩)

theorem periodic_boundary_limit {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    ∃L:ℂ,Tendsto (periodicPrimitive w) (𝓝[>] 0) (𝓝 L):=by
  apply finite_boundary_of_small_derivative (fun _ h=>periodic_primitive_derivative w h)
  simpa only [neg_zero] using (periodic_heat_zero w).neg
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Finset Filter Topology Set

noncomputable def radialValue {b:ℕ} (w:ZMod b→ℂ):ℂ:=limUnder (𝓝[>] 0) (periodicPrimitive w)
theorem primitive_at_cusp {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicPrimitive w) (𝓝[>] 0) (𝓝 (radialValue w)):=tendsto_nhds_limUnder (periodic_boundary_limit w)

theorem all_radial_cusps {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (fun m:ℕ=>∑'n:ℕ,w (n:ZMod b)*seriesTerm n*((m:ℂ)/(m+1))^n) atTop (𝓝 (radialValue w)):=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝 1):=tendsto_natCast_div_add_atTop (1:ℝ)
  have S:Tendsto (fun m=> -log (r m)) atTop (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Function.comp_def,Real.log_one,neg_zero] using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp R).neg
    · filter_upwards [eventually_gt_atTop 0] with m hm
      have rp:0<r m:=by dsimp [r];positivity
      have lt:r m<1:=(div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
      exact neg_pos.mpr (Real.log_neg rp lt)
  apply ((primitive_at_cusp w).comp S).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply tsum_congr;intro n
  have rp:0<r m:=by dsimp [r];positivity
  change w _*((heatCoeff n/n)*exp (-(-log (r m))*(n:ℝ)):ℝ)=w _*seriesTerm n*((m:ℂ)/(m+1))^n
  rw [neg_neg,mul_comm (log (r m)),Real.exp_nat_mul,Real.exp_log rp]
  simp [seriesTerm,heatCoeff,r,mul_assoc]

end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.TwistSymbols
open DirichletCharacter
private theorem jac_reduced (a b:ℕ):jacobiSym (↑(a%b):ℤ) b=jacobiSym (a:ℤ) b:=by
  rw [Int.natCast_mod,←jacobiSym.mod_left]

noncomputable def jacChar (b:ℕ) [NeZero b]:DirichletCharacter ℂ b where
  toFun a:=(jacobiSym (a.val:ℤ) b:ℂ)
  map_one':=by rw [ZMod.val_one_eq_one_mod,jac_reduced];simp
  map_mul' x y:=by rw [ZMod.val_mul,jac_reduced,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]
  map_nonunit' x h:=by
    have nu:¬IsUnit (x.val:ZMod b):=by simpa only [ZMod.natCast_zmod_val] using h
    have g:=mt (ZMod.isUnit_iff_coprime x.val b).mpr nu
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr (by exact g), Int.cast_zero]

theorem jacChar_nat (a b:ℕ) [NeZero b]:jacChar b a=(jacobiSym (a:ℤ) b:ℂ):=by
  change (jacobiSym (↑((a:ZMod b).val):ℤ) b:ℂ)=_
  rw [ZMod.val_natCast,jac_reduced]

theorem jacChar_inverse (b:ℕ) [NeZero b]:(jacChar b)⁻¹=jacChar b:=by
  ext x
  rw [MulChar.inv_apply_eq_inv']
  change ((jacobiSym _ b:ℤ):ℂ)⁻¹=((jacobiSym _ b:ℤ):ℂ)
  rcases jacobiSym.trichotomy (↑((x:ZMod b).val):ℤ) b with e|e|e <;> rw [e] <;> norm_num

private theorem jac_congr {a t m:ℕ} (eq:a≡t [MOD m]):jacobiSym (a:ℤ) m=jacobiSym (t:ℤ) m:=by
  rw [←jac_reduced a,←jac_reduced t,show a%m=t%m from eq]

private theorem conductor_witness {b d:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b)
    (dvd:d∣b) (lt:d<b):∃a:ℕ,a≡1 [MOD d] ∧ jacobiSym (a:ℤ) b= -1:=by
  obtain ⟨m,factor⟩:=dvd
  have mgt : 1 < m := by
    by_contra! small
    interval_cases m <;> simp_all
  obtain ⟨p,prime,pm⟩:=Nat.exists_prime_and_dvd (by omega : m≠1)
  obtain ⟨k,mk⟩:=pm
  let t:=d*k
  have form:b=p*t:=by rw [factor,mk];dsimp [t];ring
  have tp : 0 < t := by
    by_contra! z
    have eq : t = 0 := by omega
    simp [form,eq] at odd
  have p2:p≠2:=by rintro rfl;rw [form] at odd;omega
  let : Fact p.Prime:=⟨prime⟩
  have cp:p.Coprime t:=Nat.coprime_of_squarefree_mul (form ▸ sq)
  obtain ⟨z,nonsq⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using p2)
  have neg:jacobiSym (z.val:ℤ) p= -1:=ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using nonsq)
  obtain ⟨a,ap,at'⟩:=Nat.chineseRemainder cp z.val 1
  refine ⟨a,at'.of_dvd (dvd_mul_right d k),?_⟩
  rw [form,jacobiSym.mul_right' _ prime.ne_zero tp.ne',jac_congr ap,jac_congr at',neg,Nat.cast_one,jacobiSym.one_left]
  simp

theorem jacChar_primitive {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b):(jacChar b).IsPrimitive:=by
  let χ:=jacChar b
  let d:=χ.conductor
  have factor:χ.FactorsThrough d:=χ.factorsThrough_conductor
  have le:d≤b:=Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) factor.dvd
  change d=b
  by_contra neq
  obtain ⟨a,cong,neg⟩:=conductor_witness odd sq factor.dvd (by omega)
  have unit:IsCoprime (a:ℤ) (b:ℤ):=Int.isCoprime_iff_gcd_eq_one.mpr (by
    by_contra bad
    have zero_:=jacobiSym.eq_zero_iff_not_coprime.mpr bad
    omega)
  have image:χ (a:ZMod b)= -1:=by rw [show χ=jacChar b from rfl,jacChar_nat,neg];norm_num
  have lower:(a:ZMod d)=1:=by simpa using (ZMod.natCast_eq_natCast_iff a 1 d).mpr cong
  obtain ⟨hd,ψ,e⟩:=factor
  rw [e,←Int.cast_natCast,DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hd unit,Int.cast_natCast,lower,map_one] at image
  norm_num at image
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology
noncomputable def twistGauss (b:ℕ) [NeZero b]:ℂ:=gaussSum (jacChar b) stdAddChar

theorem twist_mode {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (k:ℕ):
    ∑a:ZMod b,jacChar b a*stdAddChar ((k:ZMod b)*a)=twistGauss b*(jacobiSym (k:ℤ) b:ℂ):=by
  have e:=gaussSum_mulShift_of_isPrimitive stdAddChar (jacChar_primitive odd sq) (k:ZMod b)
  rw [jacChar_inverse,jacChar_nat,mul_comm] at e
  exact e

end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology

theorem jacChar_int (a:ℤ) (b:ℕ) [NeZero b]:jacChar b a=(jacobiSym a b:ℂ):=by
  change (↑(jacobiSym (↑((a:ZMod b).val):ℤ) b):ℂ)=_
  congr 1
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  simp

theorem jacChar_reflect {b:ℕ} [NeZero b] (one:b%4=1) (a:ZMod b):jacChar b (-a)=jacChar b a:=by
  have e:jacChar b (-1)=1:=by
    rw [show (-1:ZMod b)=((-1:ℤ):ZMod b) by norm_num,jacChar_int,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one one)),
      ZMod.χ₄_nat_one_mod_four one,Int.cast_one]
  rw [←neg_one_mul a,map_mul,e,one_mul]

noncomputable def packet {b:ℕ} [NeZero b] (c:ℕ→ℂ) (k:ℕ) (a:ZMod b):ℂ:=
  ∑n∈range k,c n*stdAddChar ((n:ZMod b)*a)
noncomputable def centralPacket (b:ℕ) (c:ℕ→ℂ) (k:ℕ):ℂ:=
  ∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*c n
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset
open scoped ZMod

theorem jacobi_gauss_square {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b):
    twistGauss b^2=(b:ℂ):=by
  have odd:b%2=1:=by omega
  let w:ZMod b→ℂ:=jacChar b
  have eig:ZMod.dft w=twistGauss b • w:=by
    ext k
    have A:=(jacChar_primitive odd sq).fourierTransform_eq_inv_mul_gaussSum k
    rw [jacChar_inverse,jacChar_reflect one] at A
    exact A.trans (mul_comm ..)
  have A:=congrFun (ZMod.dft_dft w) 1
  rw [eig,_root_.map_smul,eig] at A
  change twistGauss b*(twistGauss b*jacChar b 1)=(b:ℂ)*jacChar b (-1) at A
  simpa only [jacChar_reflect one,map_one,mul_one,pow_two] using A

private theorem jacobi_mode_zmod {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (k:ZMod b):
    ∑a:ZMod b,jacChar b a*stdAddChar (k*a)=twistGauss b*jacChar b k:=by
  simpa only [←jacChar_nat,ZMod.natCast_zmod_val] using twist_mode odd sq k.val

private def splitNorm (b:ℕ) (h t:ZMod b) (H:h^2= -1) (T:2*t=1):ZMod b×ZMod b ≃ ZMod b×ZMod b where
  toFun z:=(z.1+h*z.2,z.1-h*z.2)
  invFun z:=(t*(z.1+z.2),-h*t*(z.1-z.2))
  left_inv:=by
    intro ⟨x,y⟩
    apply Prod.ext
    · change t*((x+h*y)+(x-h*y))=x
      linear_combination x*T
    · change -h*t*((x+h*y)-(x-h*y))=y
      linear_combination -2*t*y*H+y*T
  right_inv:=by
    intro ⟨x,y⟩
    apply Prod.ext
    · change t*(x+y)+h*(-h*t*(x-y))=x
      linear_combination -t*(x-y)*H+x*T
    · change t*(x+y)-h*(-h*t*(x-y))=y
      linear_combination t*(x-y)*H+y*T

theorem norm_jacobi_fourier {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) (i j:ZMod b):
    ∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2)=
        (b:ℂ)*jacChar b (i^2+j^2):=by
  let e:=splitNorm b h t H T
  let α:=t*(i-h*j)
  let β:=t*(i+h*j)
  let f:=fun (k x:ZMod b)=>jacChar b x*stdAddChar (k*x)
  have dec (z:ZMod b×ZMod b):f α (e z).1*f β (e z).2 =
      jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2):=by
    obtain ⟨x,y⟩:=z
    dsimp [e,splitNorm,f,α,β]
    rw [mul_mul_mul_comm,←map_mul,←AddChar.map_add_eq_mul]
    congr 2
    · linear_combination -y^2*H
    · linear_combination -2*t*j*y*H+(i*x+j*y)*T
  have prod:α*β=t^2*(i^2+j^2):=by dsimp [α,β];linear_combination -t^2*j^2*H
  have chi:jacChar b t^2=1:=by
    have A:=congrArg (jacChar b) T
    rw [map_mul,map_one] at A
    have N:jacChar b t≠0:=by intro Z;rw [Z,mul_zero] at A;exact zero_ne_one A
    change ((jacobiSym (t.val:ℤ) b:ℤ):ℂ)^2=1
    change ((jacobiSym (t.val:ℤ) b:ℤ):ℂ)≠0 at N
    rcases jacobiSym.trichotomy (t.val:ℤ) b with g|g|g
    · exact (N (by rw [g];norm_num)).elim
    · rw [g];norm_num
    · rw [g];norm_num
  calc
    _ = ∑z:ZMod b×ZMod b,f α (e z).1*f β (e z).2:=sum_congr rfl (fun z _=>(dec z).symm)
    _ = ∑z:ZMod b×ZMod b,f α z.1*f β z.2:=Equiv.sum_comp e (fun z:ZMod b×ZMod b=>f α z.1*f β z.2)
    _ = (∑x:ZMod b,f α x)*(∑y:ZMod b,f β y):=by rw [Fintype.sum_prod_type,sum_mul_sum]
    _ = _:=by
      have odd:b%2=1:=by omega
      rw [show (∑x:ZMod b,f α x)=_ from jacobi_mode_zmod odd sq α,show (∑x:ZMod b,f β x)=_ from jacobi_mode_zmod odd sq β,
        mul_mul_mul_comm,←pow_two,jacobi_gauss_square one sq,←map_mul,prod,map_mul,map_pow,chi,one_mul]
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex HurwitzZeta Finset Filter Topology
noncomputable def heatPhase (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):ℂ:=
    ZMod.stdAddChar ((z.1*classX r+z.2*classY r:ℤ):ZMod (4*b))
noncomputable def residueTransform (b:ℕ) [NeZero b] (w:ZMod b→ℂ) (z:ℤ×ℤ):ℂ:=
    ∑r:HeatClasses b,w (classIndex r)*heatPhase b r z

private theorem phase_exp (b:ℕ) [NeZero b] (r:HeatClasses b) (z:ℤ×ℤ):
    heatPhase b r z=Complex.exp (2*(Real.pi:ℂ)*I*((classX r:ℂ)/(4*b))*z.1)*
      Complex.exp (2*(Real.pi:ℂ)*I*((classY r:ℂ)/(4*b))*z.2):=by
  unfold heatPhase
  rw [ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def dualClassHeat (b:ℕ) (r:HeatClasses b) (x:ℝ):ℝ:=
    sinKernel (((classX r:ℝ)/(4*b):ℝ):UnitAddCircle) x *
      cosKernel (((classY r:ℝ)/(4*b):ℝ):UnitAddCircle) x

theorem dual_class_sum (b:ℕ) [NeZero b] (r:HeatClasses b) {x:ℝ} (xp:0<x):
    HasSum (fun z:ℤ×ℤ=> -I*(z.1:ℂ)*heatPhase b r z*
        (Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*x):ℝ)) (dualClassHeat b r x:ℂ):=by
  let L:ℝ:=4*b
  let a:ℝ:=(classX r:ℝ)/L
  let d:ℝ:=(classY r:ℝ)/L
  let f:=fun n:ℤ=> -I*(n:ℂ)*Complex.exp (2*(Real.pi:ℂ)*I*a*n)*(Real.exp (-Real.pi*(n:ℝ)^2*x):ℝ)
  let g:=fun n:ℤ=>Complex.exp (2*(Real.pi:ℂ)*I*d*n)*(Real.exp (-Real.pi*(n:ℝ)^2*x):ℝ)
  have A:HasSum f (sinKernel (a:UnitAddCircle) x:ℂ):=hasSum_int_sinKernel a xp
  have B:HasSum g (cosKernel (d:UnitAddCircle) x:ℂ):=hasSum_int_cosKernel d xp
  have both:=summable_mul_of_summable_norm A.summable.norm B.summable.norm
  have AB:HasSum (fun z:ℤ×ℤ=>f z.1*g z.2) (dualClassHeat b r x:ℂ):=by
    change HasSum _ (↑(sinKernel (a:UnitAddCircle) x*cosKernel (d:UnitAddCircle) x):ℂ)
    rw [Complex.ofReal_mul,←A.tsum_eq,←B.tsum_eq,tsum_mul_tsum_of_summable_norm A.summable.norm B.summable.norm]
    exact both.hasSum
  apply AB.congr_fun
  intro z
  rw [phase_exp,show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*x= -Real.pi*(z.1:ℝ)^2*x+ -Real.pi*(z.2:ℝ)^2*x by ring,Real.exp_add,Complex.ofReal_mul]
  dsimp only [f,g,a,d,L]
  push_cast
  ring

theorem class_dual_scale (b:ℕ) [NeZero b] (r:HeatClasses b) {t:ℝ} (tp:0<t):
    let L:ℝ:=4*b;let x:=L^2*t/Real.pi
    classHeat r t=L/x^2*dualClassHeat b r (1/x):=by
  let L:ℝ:=4*b
  let x:=L^2*t/Real.pi
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have X:0<x:=by dsimp [x,L];positivity
  change L*oddKernel _ x*evenKernel _ x=L/x^2*(_*_)
  rw [oddKernel_functional_equation,evenKernel_functional_equation]
  have S:x^(3/2:ℝ)*x^(1/2:ℝ)=x^2:=by rw [←Real.rpow_add X];norm_num
  rw [←S]
  ring

theorem periodic_heat_dual_sum (b:ℕ) [NeZero b] (w:ZMod b→ℂ) {t:ℝ} (tp:0<t):
    let L:ℝ:=4*b;let x:=L^2*t/Real.pi
    HasSum (fun z:ℤ×ℤ=>(L/x^2:ℝ)*(-I*(z.1:ℂ))*residueTransform b w z*
      (Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)):ℝ)) (periodicHeat w t):=by
  let L:ℝ:=4*b
  let x:=L^2*t/Real.pi
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have X:0<x:=by dsimp [x,L];positivity
  let g:=fun (z:ℤ×ℤ)=>(Real.exp (-Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)):ℝ)
  have D (r:HeatClasses b):HasSum
      (fun z:ℤ×ℤ=>(w (classIndex r)*(L/x^2:ℝ))*(-I*(z.1:ℂ)*heatPhase b r z*(g z:ℂ))) (w (classIndex r)*(classHeat r t:ℂ)):=by
    have A:=(dual_class_sum b r (one_div_pos.mpr X)).mul_left (w (classIndex r)*(L/x^2:ℝ))
    have E:classHeat r t=L/x^2*dualClassHeat b r (1/x):=class_dual_scale b r tp
    rw [E,Complex.ofReal_mul,←mul_assoc];exact A
  apply (hasSum_sum (s:=Finset.univ) (fun r _=>D r)).congr_fun
  intro z
  simp only [residueTransform,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  dsimp only [g,L,x]
  ring
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.TwistSymbols
open ZMod Complex Finset
noncomputable def phase (b:ℕ) [NeZero b] (n:ℤ):ℂ:=ZMod.stdAddChar (n:ZMod b)

theorem phase_add (b:ℕ) [NeZero b] (n m:ℤ):phase b (n+m)=phase b n*phase b m:=by simp only [phase,Int.cast_add,AddChar.map_add_eq_mul]
theorem phase_four_split {b k:ℕ} [NeZero b] (eq:b=4*k+1) (N:ℤ):
    phase (4*b) N=phase 4 N*phase b (-(k:ℤ)*N):=by
  dsimp only [phase]
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe,←Complex.exp_add]
  congr 1
  have E:(b:ℂ)=4*k+1:=by exact_mod_cast eq
  have B:(b:ℂ)≠0:=by exact_mod_cast NeZero.ne b
  push_cast
  field_simp
  rw [E];ring

theorem phase_half_four (j:ℤ):phase 4 (2*j)=if Even j then 1 else -1:=by
  rcases Int.even_or_odd j with e|o
  · obtain ⟨m,h⟩:=e
    rw [if_pos (show Even j from ⟨m,h⟩),h]
    have Z:((2*(m+m):ℤ):ZMod 4)=0:=by push_cast;rw [←two_mul,←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul]
    simp only [phase,Z,AddChar.map_zero_eq_one]
  · rw [if_neg (Int.not_even_iff_odd.mpr o)]
    obtain ⟨m,h⟩:=o
    have R:((2*j:ℤ):ZMod 4)=2:=by rw [h];push_cast;rw [mul_add,←mul_assoc,show (2:ZMod 4)*2=0 by decide,zero_mul,zero_add,mul_one]
    unfold phase
    rw [R,show (2:ZMod 4)=((2:ℤ):ZMod 4) by rfl,ZMod.stdAddChar_coe]
    norm_num only [Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast]
    rw [show 2*(Real.pi:ℂ)*I*2/4=Real.pi*I by ring,Complex.exp_pi_mul_I]

theorem double_period_sum {b:ℕ} [NeZero b] (odd:b%2=1) (j:ℤ) (g:ZMod b→ℂ):
    ∑ v∈range (2*b),phase 4 (2*(j*v))*g (v:ZMod b)=
      if Even j then 2*∑v∈range b,g (v:ZMod b) else 0:=by
  rw [show 2*b=b+b by omega,Finset.sum_range_add]
  by_cases e:Even j
  · rw [if_pos e]
    simp only [phase_half_four,Even.mul_right e,if_true,one_mul,Nat.cast_add,ZMod.natCast_self,zero_add]
    rw [two_mul]
  · rw [if_neg e]
    rw [←Finset.sum_add_distrib]
    apply sum_eq_zero
    intro v _
    have O:Odd j:=Int.not_even_iff_odd.mp e
    have B:Odd (b:ℤ):=by exact_mod_cast Nat.odd_iff.mpr odd
    have D:Even (j*((b+v:ℕ):ℤ)) ↔ ¬Even (j*(v:ℤ)):=by
      rw [Nat.cast_add]
      simp only [Int.even_mul,e,false_or,Int.even_add,Int.not_even_iff_odd.mpr B,false_iff]
    rw [Nat.cast_add] at D
    simp only [phase_half_four,Nat.cast_add,ZMod.natCast_self,zero_add,D]
    by_cases hv:Even (j*(v:ℤ)) <;> simp [hv]

theorem sum_fin_residues {b:ℕ} [NeZero b] (g:ZMod b→ℂ):
    (∑v∈range b,g (v:ZMod b))=∑x:ZMod b,g x:=by
  cases b with
  | zero=>exact (NeZero.ne 0 rfl).elim
  | succ n=>
    rw [←Fin.sum_univ_eq_sum_range (fun v:ℕ=>g (v:ZMod (n+1))) (n+1)]
    apply sum_congr rfl
    intro v _
    congr 1
    exact ZMod.natCast_zmod_val (n:=n+1) v
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols
def X (b u:ℕ):ZMod b:=4*(u:ZMod b)+1
def Y (b v:ℕ):ZMod b:=2*(v:ZMod b)
noncomputable def twistPair (b:ℕ) [NeZero b] (i j x y:ZMod b):ℂ:=
  jacChar b (x^2+y^2)*stdAddChar (i*x+j*y)

theorem entry_phase {b k:ℕ} [NeZero b] (eq:b=4*k+1) (r:HeatClasses b) (z:ℤ×ℤ):
    jacChar b (classIndex r)*heatPhase b r z=
      phase 4 z.1*phase 4 (2*(z.2*r.2.val))*twistPair b (-(k:ZMod b)*z.1) (-(k:ZMod b)*z.2) (X b r.1) (Y b r.2):=by
  let x:=classX r
  let y:=classY r
  have S:phase 4 (z.1*x+z.2*y)=phase 4 z.1*phase 4 (2*(z.2*r.2.val)):=by
    rw [←phase_add];unfold phase
    congr 1
    dsimp [x,y,classX,classY]
    push_cast
    rw [show (4:ZMod 4)=0 by decide];ring
  have Px:(x:ZMod b)=X b r.1:=by simp [x,classX,X]
  have Py:(y:ZMod b)=Y b r.2:=by simp [y,classY,Y]
  change jacChar b ((x^2+y^2:ℤ):ZMod b)*phase (4*b) (z.1*x+z.2*y)=_
  rw [phase_four_split eq,S]
  dsimp only [twistPair,phase]
  push_cast
  rw [Px,Py,show -(k:ZMod b)*((z.1:ZMod b)*X b r.1+z.2*Y b r.2)=(-(k:ZMod b)*z.1)*X b r.1+(-(k:ZMod b)*z.2)*Y b r.2 by ring]
  ring

theorem pair_sum {b:ℕ} [NeZero b] (t:ZMod b) (T:2*t=1) (g:ZMod b→ZMod b→ℂ):
    (∑u∈range b,∑v∈range b,g (X b u) (Y b v))=∑z:ZMod b×ZMod b,g z.1 z.2:=by
  let e:ZMod b×ZMod b≃ZMod b×ZMod b:={
    toFun:=fun z=>(4*z.1+1,2*z.2)
    invFun:=fun z=>(t^2*(z.1-1),t*z.2)
    left_inv:=by
      intro ⟨x,y⟩
      apply Prod.ext
      · change t^2*(4*x+1-1)=x
        linear_combination (2*t+1)*x*T
      · change t*(2*y)=y
        linear_combination y*T
    right_inv:=by
      intro ⟨x,y⟩
      apply Prod.ext
      · change 4*(t^2*(x-1))+1=x
        linear_combination (2*t+1)*(x-1)*T
      · change 2*(t*y)=y
        linear_combination y*T }
  have inner (u:ℕ):(∑v∈range b,g (X b u) (Y b v))=∑y:ZMod b,g (X b u) (2*y):=sum_fin_residues (fun y=>g (X b u) (2*y))
  simp_rw [inner]
  rw [show (∑u∈range b,∑y:ZMod b,g (X b u) (2*y))=∑x:ZMod b,∑y:ZMod b,g (4*x+1) (2*y) from sum_fin_residues (fun x=>∑y:ZMod b,g (4*x+1) (2*y))]
  simpa only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk] using Equiv.sum_comp e (fun z:ZMod b×ZMod b=>g z.1 z.2)

theorem twist_residue_transform {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) (z:ℤ×ℤ):
    residueTransform b (jacChar b) z=
      if Even z.2 then phase 4 z.1*(2*(b:ℂ))*jacChar b ((z.1^2+z.2^2:ℤ):ZMod b) else 0:=by
  let i:ZMod b:= -(k:ZMod b)*(z.1:ZMod b)
  let j:ZMod b:= -(k:ZMod b)*(z.2:ZMod b)
  have odd:b%2=1:=by omega
  have P (u:ℕ): (∑v∈range (2*b),phase 4 (2*(z.2*v))*twistPair b i j (X b u) (Y b v))=
      if Even z.2 then 2*∑v∈range b,twistPair b i j (X b u) (Y b v) else 0:=
     double_period_sum odd z.2 (fun y=>twistPair b i j (X b u) (2*y))
  unfold residueTransform
  simp_rw [entry_phase eq]
  simp only [Fintype.sum_prod_type,HeatClasses]
  change (∑u:Fin b,∑v:Fin (2*b),phase 4 z.1*phase 4 (2*(z.2*(v.val:ℤ)))*twistPair b i j (X b u) (Y b v))=_
  simp_rw [mul_assoc,←mul_sum]
  have E (u:Fin b):(∑v:Fin (2*b),phase 4 (2*(z.2*(v.val:ℤ)))*twistPair b i j (X b u) (Y b v))=
     if Even z.2 then 2*∑v∈range b,twistPair b i j (X b u) (Y b v) else 0:=by
    exact (Fin.sum_univ_eq_sum_range (fun v:ℕ=>phase 4 (2*(z.2*(v:ℤ)))*twistPair b i j (X b u) (Y b v)) (2*b)).trans (P u)
  simp_rw [E]
  by_cases even:Even z.2
  · simp only [even,if_true,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun u:ℕ=>∑v∈range b,twistPair b i j (X b u) (Y b v)) b,pair_sum t T]
    change phase 4 z.1*(2*(∑v:ZMod b×ZMod b,jacChar b (v.1^2+v.2^2)*stdAddChar (i*v.1+j*v.2)))=_
    rw [norm_jacobi_fourier (by omega) sq h t H T]
    have K4:4*(k:ZMod b)= -1:=by
      have A:((b:ℕ):ZMod b)=4*(k:ZMod b)+1:=by simpa using congrArg (fun v:ℕ=>(v:ZMod b)) eq
      rw [ZMod.natCast_self] at A
      linear_combination -A
    have unit:jacChar b (k:ZMod b)≠0:=by
      have A:=congrArg (jacChar b) K4
      rw [map_mul, jacChar_reflect (by omega),map_one] at A
      intro bad;rw [bad,mul_zero] at A;exact zero_ne_one A
    have unit2:jacChar b (k:ZMod b)^2=1:=by
      rw [jacChar_nat] at unit ⊢
      rcases jacobiSym.trichotomy (k:ℤ) b with g|g|g
      · exact (unit (by rw [g];norm_num)).elim
      · rw [g];norm_num
      · rw [g];norm_num
    have normId:i^2+j^2=(k:ZMod b)^2*((z.1^2+z.2^2:ℤ):ZMod b):=by dsimp [i,j];push_cast;ring
    rw [normId,map_mul,map_pow,unit2,one_mul]
  · simp [even]
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex PowerfulEuclid.TwistSymbols Set

def flipX:(ℤ×ℤ)≃(ℤ×ℤ) where
  toFun z:=(-z.1,z.2)
  invFun z:=(-z.1,z.2)
  left_inv z:=by simp
  right_inv z:=by simp
noncomputable def twistRaw (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  jacChar b ((z.1^2+z.2^2:ℤ):ZMod b)*(z.1:ℂ)*(Real.exp (-t*((z.1:ℝ)^2+(z.2:ℝ)^2)):ℝ)
noncomputable def primaryTerm (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  if z.1%4=1 ∧ Even z.2 then twistRaw b t z else 0
noncomputable def fourTerm (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):ℂ:=
  if Even z.2 then (-I*phase 4 z.1)*twistRaw b t z else 0

theorem phase_four_table (i:ℤ):phase 4 i=if i%4=0 then 1 else if i%4=1 then I else if i%4=2 then -1 else -I:=by
  have A:phase 4 i=phase 4 (i%4):=by
    unfold phase
    congr 1
    exact (ZMod.intCast_mod i 4).symm
  have B:phase 4 1=I:=by
    unfold phase
    rw [ZMod.stdAddChar_coe]
    norm_num only [Int.cast_one,Nat.cast_ofNat]
    rw [show 2*(Real.pi:ℂ)*I*1/4=Real.pi/2*I by ring,Complex.exp_pi_div_two_mul_I]
  have C:phase 4 2= -1:=by simpa using phase_half_four 1
  rw [A]
  have R:i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3:=by omega
  rcases R with h|h|h|h
  · simp [h,phase]
  · simp [h,B]
  · simp [h,C]
  · simp only [h,show (3:ℤ)≠0 by decide,show (3:ℤ)≠1 by decide,show (3:ℤ)≠2 by decide,if_false]
    rw [show (3:ℤ)=1+2 by decide,phase_add,B,C,mul_neg_one]

theorem primary_full_sum (b:ℕ) [NeZero b] {t:ℝ} (tp:0<t):
    HasSum (primaryTerm b t) (periodicHeat (jacChar b) t):=by
  let g:ℤ×ℤ→ℤ×ℤ:=fun v=>(4*v.1+1,2*v.2)
  have inj:Function.Injective g:=by
    intro ⟨x,y⟩ ⟨u,v⟩ H
    have A:=congrArg Prod.fst H
    have B:=congrArg Prod.snd H
    change 4*x+1=4*u+1 at A
    change 2*y=2*v at B
    exact Prod.ext (by omega) (by omega)
  apply (inj.hasSum_iff (f:=primaryTerm b t) (fun z absent=>?_)).mp
  · apply (periodic_point_heat (jacChar b) tp).congr_fun
    intro v
    have N:((heatIndex v:ℕ):ℤ)=(4*v.1+1)^2+(2*v.2)^2:=
      (Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)).trans (norm_squares _)
    have R:(heatIndex v:ℝ)=(4*(v.1:ℝ)+1)^2+(2*(v.2:ℝ))^2:=by exact_mod_cast N
    have Z:(heatIndex v:ZMod b)=(((4*v.1+1)^2+(2*v.2)^2:ℤ):ZMod b):=by
      exact_mod_cast congrArg (fun j:ℤ=>(j:ZMod b)) N
    symm
    change weightedPoint (jacChar b) t v=if (4*v.1+1)%4=1 ∧ Even (2*v.2) then twistRaw b t (g v) else 0
    rw [if_pos (And.intro (by omega) (even_two_mul _))]
    simp only [weightedPoint,twistRaw,Z,R,g,primaryPoint,Complex.ofReal_mul]
    push_cast
    ring
  · unfold primaryTerm
    rw [if_neg]
    rintro ⟨hc,he⟩
    apply absent
    exact ⟨(z.1/4,z.2/2),Prod.ext (by change 4*(z.1/4)+1=z.1;omega)
      (by obtain ⟨k,h⟩:=he;change 2*(z.2/2)=z.2;omega)⟩

theorem folded_terms (b:ℕ) [NeZero b] (t:ℝ) (z:ℤ×ℤ):
    fourTerm b t z+fourTerm b t (flipX z)=2*(primaryTerm b t z+primaryTerm b t (flipX z)):=by
  have N:twistRaw b t (flipX z)= -twistRaw b t z:=by
    simp [twistRaw,flipX,neg_sq]
  simp only [fourTerm,primaryTerm,N]
  change (if Even z.2 then (-I*phase 4 z.1)*twistRaw b t z else 0)+
    (if Even z.2 then (-I*phase 4 (-z.1))*(-twistRaw b t z) else 0)=
    2*((if z.1%4=1 ∧ Even z.2 then twistRaw b t z else 0)+(if (-z.1)%4=1 ∧ Even z.2 then -twistRaw b t z else 0))
  by_cases E:Even z.2
  · rw [phase_four_table,phase_four_table]
    have R:z.1%4=0 ∨ z.1%4=1 ∨ z.1%4=2 ∨ z.1%4=3:=by omega
    rcases R with h|h|h|h
    all_goals first | have r:(-z.1)%4=0:=by omega | have r:(-z.1)%4=1:=by omega | have r:(-z.1)%4=2:=by omega | have r:(-z.1)%4=3:=by omega
    all_goals simp [E,h,r,Complex.I_mul_I] <;> ring
  · simp [E]
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex PowerfulEuclid.TwistSymbols Filter Topology
noncomputable def twistScale (b:ℕ):ℝ:=Real.pi/(4*b)

theorem twist_heat_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {s:ℝ} (sp:0<s):
    periodicHeat (jacChar b) s=((twistScale b/s)^2:ℝ)*periodicHeat (jacChar b) ((twistScale b)^2/s):=by
  let L:ℝ:=4*b
  let x:=L^2*s/Real.pi
  let u:=Real.pi/x
  let A:ℂ:=(L/x^2:ℝ)*(2*(b:ℂ))
  let P:=periodicHeat (jacChar b)
  have bp:0 < (b:ℝ):=by exact_mod_cast NeZero.pos b
  have lp:0<L:=by dsimp [L];positivity
  have xp:0<x:=by dsimp [x];positivity
  have up:0<u:=div_pos Real.pi_pos xp
  have orig:=periodic_heat_dual_sum b (jacChar b) sp
  have D:HasSum (fun z=>A*fourTerm b u z) (P s):=by
    apply orig.congr_fun
    intro z
    rw [twist_residue_transform eq sq h t H T]
    change A*fourTerm b u z=(L/x^2:ℝ)*(-I*(z.1:ℂ))*(if Even z.2 then _ else 0)*(Real.exp _:ℝ)
    by_cases E:Even z.2
    · simp only [fourTerm,E,if_true,twistRaw]
      rw [show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)= -u*((z.1:ℝ)^2+(z.2:ℝ)^2) by dsimp [u];ring]
      dsimp only [A]
      ring
    · simp [E,fourTerm]
  have Q:HasSum (primaryTerm b u) (P u):=primary_full_sum b up
  have DD:=D.add (flipX.hasSum_iff.mpr D)
  have QQ:=(Q.add (flipX.hasSum_iff.mpr Q)).mul_left (A*2)
  have num:P s+P s=(A*2)*(P u+P u):=by
    apply DD.unique
    apply QQ.congr_fun
    intro z
    change A*fourTerm b u z+A*fourTerm b u (flipX z)=A*2*(primaryTerm b u z+primaryTerm b u (flipX z))
    rw [←mul_add,folded_terms];ring
  have E:u=(twistScale b)^2/s:=by
    dsimp [u,x,L,twistScale];field_simp [sp.ne',bp.ne',Real.pi_ne_zero]
    <;> ring
  have scale:A*2=(((twistScale b/s)^2:ℝ):ℂ):=by
    dsimp [A,x,L,twistScale]
    push_cast
    have B:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
    have Pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have S:(s:ℂ)≠0:=by exact_mod_cast sp.ne'
    field_simp [B,Pi,S]
    <;> ring
  rw [scale,E] at num
  change P s=_ at *
  linear_combination num/2
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Real Filter Topology Set Finset PowerfulEuclid.TwistSymbols

theorem periodic_zero_at_infinity {b:ℕ} [NeZero b] (w:ZMod b→ℂ):
    Tendsto (periodicPrimitive w) atTop (𝓝 0):=by
  let C:=∑j:ZMod b,‖w j‖
  let g:=fun (t:ℝ) (n:ℕ)=>w (n:ZMod b)*((heatCoeff n/n)*exp (-t*n):ℝ)
  have each (n:ℕ):Tendsto (fun t=>g t n) atTop (𝓝 (0:ℂ)):=by
    by_cases z:n=0
    · simp [g,z]
    · have N:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
      have inf:Tendsto (fun t:ℝ=> -(t*(n:ℝ))) atTop atBot:=tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const N)
      have R:Tendsto (fun t:ℝ=>(heatCoeff n/n)*exp (-t*n)) atTop (𝓝 0):=by
        simpa only [neg_mul,mul_zero,Function.comp_def] using (tendsto_exp_atBot.comp inf).const_mul (heatCoeff n/n)
      simpa only [g,Complex.ofReal_zero,mul_zero,Function.comp_def] using ((Complex.continuous_ofReal.tendsto _).comp R).const_mul (w (n:ZMod b))
  have bd:∀ᶠ t:ℝ in atTop,∀n:ℕ,‖g t n‖≤C*‖heatCoeff n*exp (-(1:ℝ)*n)‖:=by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht n
    dsimp only [g]
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul (single_le_sum (fun j _=>norm_nonneg (w j)) (mem_univ (n:ZMod b)))
      (PowerfulEuclid.CoefficientGrowth.GaussianShells.envelope n ht) (norm_nonneg _) (sum_nonneg (fun j _=>norm_nonneg (w j)))
  change Tendsto (fun t=>∑'n,g t n) atTop (𝓝 0)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence ((curve_heat (by norm_num : (0:ℝ)<1)).summable.norm.mul_left C) each bd

theorem twist_primitive_reflection {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {s:ℝ} (sp:0<s):
    periodicPrimitive (jacChar b) s+periodicPrimitive (jacChar b) ((twistScale b)^2/s)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  let F:=fun s:ℝ=>P s+P (c^2/s)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have flat (s:ℝ) (sp:0<s):HasDerivAt F 0 s:=by
    have inv:HasDerivAt (fun x:ℝ=>c^2/x) (-(c/s)^2) s:=by
      simpa [Pi.div_def,div_pow,neg_div] using ((hasDerivAt_const s (c^2)).div (hasDerivAt_id s) sp.ne')
    have d:=(periodic_primitive_derivative (jacChar b) sp).add
      ((periodic_primitive_derivative (jacChar b) (div_pos (sq_pos_of_pos cp) sp)).scomp s inv)
    have v: -periodicHeat (jacChar b) s+(-(c/s)^2) • (-(periodicHeat (jacChar b) (c^2/s)))=0:=by
      rw [twist_heat_fricke eq sq h t H T sp,Complex.real_smul,Complex.ofReal_neg]
      dsimp only [c];ring
    rw [←v];exact d
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) sp cp
  change F s=2*P c
  rw [con]
  dsimp only [F]
  rw [show c^2/c=c by field_simp [cp.ne'],two_mul]

theorem accelerated_twist_radial_value {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1):
    radialValue (jacChar b)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have inf:Tendsto (fun s:ℝ=>c^2/s) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos cp))
  have R: Tendsto (fun _:ℝ=>2*P c) (𝓝[>] 0) (𝓝 (2*P c)):=tendsto_const_nhds
  have Z:=R.sub ((periodic_zero_at_infinity (jacChar b)).comp inf)
  rw [sub_zero] at Z
  apply tendsto_nhds_unique (primitive_at_cusp (jacChar b))
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with s sp
  change 2*P c-P (c^2/s)=P s
  exact sub_eq_iff_eq_add.mpr (twist_primitive_reflection eq sq h t H T sp).symm
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset PowerfulEuclid.TwistSymbols

theorem ordinary_to_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (h t:ZMod b) (H:h^2= -1) (T:2*t=1) {L:ℂ}
    (ord:Tendsto (fun k=>∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n) atTop (𝓝 L)):
    L=2*∑'n:ℕ,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ):=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have A:=(Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ord).comp (Filter.tendsto_map.comp R)
  have E:L=radialValue (jacChar b):=by
    apply tendsto_nhds_unique A
    apply (all_radial_cusps (jacChar b)).congr
    intro m
    apply tsum_congr;intro n
    simp [jacChar_nat,r]
  rw [E,accelerated_twist_radial_value eq sq h t H T]
  congr 1
  apply tsum_congr;intro n
  simp [periodicPrimitive,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.TwistSymbols
open Finset

def hyperUnits (K:Type*) [Field K] (two:(2:K)≠0):
    {z:K×K // z.2^2=z.1^2+1} ≃ Kˣ where
  toFun z:=⟨z.val.2-z.val.1,z.val.2+z.val.1,by linear_combination z.property,by linear_combination z.property⟩
  invFun w:=⟨(((↑w⁻¹:K)-(w:K))/2,((w:K)+(↑w⁻¹:K))/2),by
    change ((↑w+(↑w⁻¹:K))/2)^2=(((↑w⁻¹:K)-↑w)/2)^2+1
    field_simp
    have one_:(w:K)*(↑w⁻¹:K)=1:=w.mul_inv
    linear_combination 4*one_⟩
  left_inv:=by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · change ((y+x)-(y-x))/2=x
      field_simp;ring
    · change ((y-x)+(y+x))/2=y
      field_simp;ring
  right_inv:=by
    intro w
    apply Units.ext
    change ((w:K)+(↑w⁻¹:K))/2-((↑w⁻¹:K)-(w:K))/2=(w:K)
    field_simp;ring

theorem norm_direction_balance (K:Type*) [Field K] [Fintype K] [DecidableEq K]
    (odd:ringChar K≠2) (two:(2:K)≠0):∑x:K,quadraticChar K (x^2+1)= -1:=by
  classical
  let e:(Σx:K,{y:K // y^2=x^2+1})≃{z:K×K // z.2^2=z.1^2+1}:={
    toFun:=fun z=>⟨(z.1,z.2.val),z.2.property⟩
    invFun:=fun z=>⟨z.val.1,⟨z.val.2,z.property⟩⟩
    left_inv:=by rintro ⟨x,⟨y,h⟩⟩;rfl
    right_inv:=by rintro ⟨⟨x,y⟩,h⟩;rfl}
  have c:=Fintype.card_congr (e.trans (hyperUnits K two))
  rw [Fintype.card_sigma,Fintype.card_units] at c
  have p:=Fintype.card_pos (α:=K)
  have C:(∑x:K,(Fintype.card {y:K // y^2=x^2+1}:ℤ))=(Fintype.card K:ℤ)-1:=by
    have h:(∑x:K,Fintype.card {y:K // y^2=x^2+1})+1=Fintype.card K:=by omega
    have h':(∑x:K,(Fintype.card {y:K // y^2=x^2+1}:ℤ))+1=Fintype.card K:=by exact_mod_cast h
    omega
  have V (x:K):(Fintype.card {y:K // y^2=x^2+1}:ℤ)=quadraticChar K (x^2+1)+1:=by
    have V:=quadraticChar_card_sqrts odd (x^2+1)
    rw [Set.toFinset_card,←Nat.card_eq_fintype_card] at V
    rw [←Nat.card_eq_fintype_card]
    exact V
  simp_rw [V] at C
  rw [sum_add_distrib] at C
  have c1:(∑_:K,(1:ℤ))=Fintype.card K:=by simp
  rw [c1] at C
  omega
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open Finset
section
variable {K:Type*} [Field K] [Fintype K] [DecidableEq K]
noncomputable def W (x:K):ℂ:=(quadraticChar K x:ℤ)

theorem chart_row (odd:ringChar K≠2) (two:(2:K)≠0) (ψ:AddChar K ℂ) (i j x:K):
    (∑y:K,W (x^2+y^2)*ψ (i*x+j*y))=
      (∑t:K,W (t^2+1)*ψ ((i+j*t)*x)) + if x=0 then ∑y:K,ψ (j*y) else 0:=by
  classical
  by_cases zero:x=0
  · subst x
    have B:(∑t:K,W (t^2+1))= -1:=by unfold W;exact_mod_cast norm_direction_balance K odd two
    have V (y:K):W (y^2)*ψ (j*y)=ψ (j*y)-(if y=0 then 1 else 0):=by
      by_cases z:y=0
      · simp [z,W]
      · simp [z,W,quadraticChar_sq_one' z]
    simp only [zero_pow (by decide:2≠0),zero_add,mul_zero,AddChar.map_zero_eq_one,mul_one,if_true]
    simp_rw [V]
    rw [sum_sub_distrib,B]
    simp
    ring
  · simp only [if_neg zero,add_zero]
    let e:=Equiv.mulLeft₀ x zero
    rw [←Equiv.sum_comp e (fun y:K=>W (x^2+y^2)*ψ (i*x+j*y))]
    apply sum_congr rfl
    intro t _
    change W (x^2+(x*t)^2)*ψ (i*x+j*(x*t))=_
    rw [show x^2+(x*t)^2=x^2*(t^2+1) by ring,show i*x+j*(x*t)=(i+j*t)*x by ring]
    simp [W,map_mul,quadraticChar_sq_one' zero]

theorem finite_field_norm_fourier (odd:ringChar K≠2) (two:(2:K)≠0) (ψ:AddChar K ℂ)
    (freq:∀a:K,(∑x:K,ψ (a*x))=if a=0 then (Fintype.card K:ℂ) else 0) (i j:K):
    ∑z:K×K,(quadraticChar K (z.1^2+z.2^2):ℂ)*ψ (i*z.1+j*z.2)=
      (Fintype.card K:ℂ)*(quadraticChar K (i^2+j^2):ℂ):=by
  classical
  change (∑z:K×K,W (z.1^2+z.2^2)*ψ (i*z.1+j*z.2))=(Fintype.card K:ℂ)*W (i^2+j^2)
  rw [Fintype.sum_prod_type]
  simp_rw [chart_row odd two ψ i j]
  rw [sum_add_distrib,sum_comm]
  simp_rw [←mul_sum,freq]
  simp only [sum_ite_eq',mem_univ,if_true]
  by_cases z:j=0
  · subst j
    by_cases zero:i=0
    · subst i
      have B:(∑t:K,W (t^2+1))= -1:=by unfold W;exact_mod_cast norm_direction_balance K odd two
      simp only [zero_mul,add_zero,if_true,zero_pow (by decide:2≠0),zero_add,←sum_mul,B]
      simp [W]
    · simp [zero,W,quadraticChar_sq_one' zero]
  · let t:K:= -i/j
    have iff (v:K):i+j*v=0 ↔ v=t:=by dsimp only [t];rw [eq_div_iff z];constructor <;> intro h <;> linear_combination h
    simp_rw [iff, mul_ite, mul_zero]
    simp only [sum_ite_eq',mem_univ,if_true,if_neg z,add_zero]
    have P:j^2*(t^2+1)=i^2+j^2:=by dsimp [t];field_simp <;> ring
    rw [←P]
    simp [W,map_mul,quadraticChar_sq_one' z,mul_comm]
end
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open Finset
def NormEigenvalue (b:ℕ) [NeZero b]:Prop:=∀ψ:AddChar (ZMod b) ℂ,ψ.IsPrimitive →
  ∀i j:ZMod b,(∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*ψ (i*z.1+j*z.2))=(b:ℂ)*jacChar b (i^2+j^2)

theorem prime_norm_eigenvalue {p:ℕ} [Fact p.Prime] (odd:p≠2):NormEigenvalue p:=by
  intro ψ prim i j
  have two:(2:ZMod p)≠0:=by
    change ((2:ℕ):ZMod p)≠0
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
    exact odd
  have eq (z:ZMod p):jacChar p z=(quadraticChar (ZMod p) z:ℂ):=by
    change (jacobiSym (z.val:ℤ) p:ℂ)=_
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simp
  simp_rw [eq]
  simpa only [ZMod.card] using finite_field_norm_fourier ((ZMod.ringChar_zmod_n p).substr odd) two ψ
    (fun a=>by simpa only [mul_comm a,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift a prim) i j

theorem norm_eigenvalue_one:NormEigenvalue 1:=by
  intro ψ _ i j
  simp [jacChar,jacobiSym.one_right,Subsingleton.elim i 0,Subsingleton.elim j 0]
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open Finset ZMod

theorem primitive_left {A B R:Type*} [CommRing A] [CommRing B] [CommRing R]
    (e:R≃+*A×B) {ψ:AddChar R ℂ} (prim:ψ.IsPrimitive):
    (ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl A B))).IsPrimitive:=by
  intro a nz trivial_
  have u:e.symm (a,0)≠0:=by intro Z;apply nz;simpa using congrArg (fun z:R=>(e z).1) Z
  apply prim u
  ext z
  have V:=DFunLike.congr_fun trivial_ (e z).1
  change ψ (e.symm (a*(e z).1,0))=1 at V
  change ψ (e.symm (a,0)*z)=1
  convert V using 2
  apply e.injective
  simp
  ext <;> simp

theorem primitive_right {A B R:Type*} [CommRing A] [CommRing B] [CommRing R]
    (e:R≃+*A×B) {ψ:AddChar R ℂ} (prim:ψ.IsPrimitive):
    (ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr A B))).IsPrimitive:=by
  intro b nz trivial_
  have u:e.symm (0,b)≠0:=by intro Z;apply nz;simpa using congrArg (fun z:R=>(e z).2) Z
  apply prim u
  ext z
  have V:=DFunLike.congr_fun trivial_ (e z).2
  change ψ (e.symm (0,b*(e z).2))=1 at V
  change ψ (e.symm (0,b)*z)=1
  convert V using 2
  apply e.injective
  simp
  ext <;> simp

def regroup {A B R:Type*} (e:R≃A×B):R×R≃(A×A)×(B×B) where
  toFun z:=(((e z.1).1,(e z.2).1),((e z.1).2,(e z.2).2))
  invFun z:=(e.symm (z.1.1,z.2.1),e.symm (z.1.2,z.2.2))
  left_inv:=by intro p;simp
  right_inv:=by intro p;simp

theorem coprime_norm_eigenvalue {a b:ℕ} [NeZero a] [NeZero b] (cop:a.Coprime b)
    (ha:NormEigenvalue a) (hb:NormEigenvalue b):NormEigenvalue (a*b):=by
  intro ψ prim i j
  let e:=ZMod.chineseRemainder cop
  let ψa:=ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl (ZMod a) (ZMod b)))
  let ψb:=ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod a) (ZMod b)))
  have split (z:ZMod (a*b)):ψ z=ψa (e z).1*ψb (e z).2:=by
    change ψ z=ψ (e.symm ((e z).1,0))*ψ (e.symm (0,(e z).2))
    rw [←AddChar.map_add_eq_mul,←map_add]
    simp
  have chi (z:ZMod (a*b)):jacChar (a*b) z=jacChar a (e z).1*jacChar b (e z).2:=by
    have cast (m:ℕ):jacChar (a*b) (m:ZMod (a*b))=jacChar a m*jacChar b m:=by
      rw [jacChar_nat,jacChar_nat,jacChar_nat,jacobiSym.mul_right' _ (NeZero.ne a) (NeZero.ne b),Int.cast_mul]
    have V:=cast z.val
    have Z:e z=((z.val:ZMod a),(z.val:ZMod b)):=by
      calc
        _ = e (z.val:ZMod (a*b)):=by rw [ZMod.natCast_zmod_val]
        _ = _:=by rw [map_natCast];rfl
    rw [Z]
    simpa only [ZMod.natCast_zmod_val] using V
  let fa:=fun z:ZMod a×ZMod a=>jacChar a (z.1^2+z.2^2)*ψa ((e i).1*z.1+(e j).1*z.2)
  let fb:=fun z:ZMod b×ZMod b=>jacChar b (z.1^2+z.2^2)*ψb ((e i).2*z.1+(e j).2*z.2)
  let E:=regroup e.toEquiv
  have norm (x y:ZMod (a*b)):e (x^2+y^2)=((e x).1^2+(e y).1^2,(e x).2^2+(e y).2^2):=by
    apply Prod.ext <;> simp [pow_two]
  have phase (x y:ZMod (a*b)):e (i*x+j*y)=((e i).1*(e x).1+(e j).1*(e y).1,(e i).2*(e x).2+(e j).2*(e y).2):=by
    apply Prod.ext <;> simp
  have point (z:ZMod (a*b)×ZMod (a*b)):
      jacChar (a*b) (z.1^2+z.2^2)*ψ (i*z.1+j*z.2)=fa (E z).1*fb (E z).2:=by
    rw [chi,split,norm,phase]
    exact mul_mul_mul_comm _ _ _ _
  simp_rw [point]
  rw [Equiv.sum_comp E (fun z=>fa z.1*fb z.2),Fintype.sum_prod_type,←sum_mul_sum]
  rw [ha ψa (primitive_left e prim),hb ψb (primitive_right e prim),chi]
  rw [norm,Nat.cast_mul]
  change (a:ℂ)*_*((b:ℂ)*_)=((a:ℂ)*b)*(_*_)
  ring
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open Finset ZMod

theorem squarefree_norm_eigenvalue (b:ℕ) [NeZero b] (odd:b%2=1) (sq:Squarefree b):
    NormEigenvalue b:=by
  let law:=fun n:ℕ=>n%2=1 → Squarefree n → ∀nz:NeZero n,@NormEigenvalue n nz
  have all_:∀n:ℕ,law n:=by
    apply Nat.recOnPrimeCoprime
    · intro odd
      contradiction
    · intro p k hp
      cases k with
      | zero=>rw [pow_zero];intro _ _ nz;exact norm_eigenvalue_one
      | succ k=>
        letI : Fact p.Prime:=⟨hp⟩
        intro odd' sf nz
        have eq: k+1=1:=((Nat.squarefree_pow_iff hp.ne_one (Nat.succ_ne_zero _)).mp sf).2
        have K:k=0:=by omega
        subst k
        simpa only [Nat.zero_add,pow_one] using (show NormEigenvalue p from by
          letI : Fact p.Prime:=⟨hp⟩
          apply prime_norm_eigenvalue
          intro eq
          subst p
          norm_num at odd')
    · intro a b ha hb cop A B mod_ sf nz
      letI : NeZero a:=⟨by omega⟩
      letI : NeZero b:=⟨by omega⟩
      have splits:Squarefree a ∧ Squarefree b:=(Nat.squarefree_mul cop).mp sf
      have ma:a%2=1:=by rw [Nat.mul_mod] at mod_;rcases Nat.mod_two_eq_zero_or_one a with e|e <;> simp_all
      have mb:b%2=1:=by rw [Nat.mul_mod] at mod_;rcases Nat.mod_two_eq_zero_or_one b with e|e <;> simp_all
      exact coprime_norm_eigenvalue cop (A ma splits.1 inferInstance) (B mb splits.2 inferInstance)
  exact all_ b odd sq inferInstance

theorem odd_norm_fourier {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (i j:ZMod b):
    ∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*stdAddChar (i*z.1+j*z.2)=
      (b:ℂ)*jacChar b (i^2+j^2):=
  squarefree_norm_eigenvalue b odd sq stdAddChar (isPrimitive_stdAddChar b) i j
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Complex ZMod Finset PowerfulEuclid.TwistSymbols Filter Topology
theorem squarefree_twist_residue_transform {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    (z:ℤ×ℤ):
    residueTransform b (jacChar b) z=
      if Even z.2 then phase 4 z.1*(2*(b:ℂ))*jacChar b ((z.1^2+z.2^2:ℤ):ZMod b) else 0:=by
  let t:ZMod b:=(2*k+1:ℕ)
  have T:2*t=1:=by
    have Z:((4*k+1:ℕ):ZMod b)=0:=by rw [←eq,ZMod.natCast_self]
    dsimp only [t];push_cast at Z ⊢;linear_combination Z
  let i:ZMod b:= -(k:ZMod b)*(z.1:ZMod b)
  let j:ZMod b:= -(k:ZMod b)*(z.2:ZMod b)
  have odd:b%2=1:=by omega
  have P (u:ℕ): (∑v∈range (2*b),phase 4 (2*(z.2*v))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
      if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=
     double_period_sum odd z.2 (fun y=>PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (2*y))
  unfold residueTransform
  simp_rw [entry_phase eq]
  simp only [Fintype.sum_prod_type,HeatClasses]
  change (∑u:Fin b,∑v:Fin (2*b),phase 4 z.1*phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=_
  simp_rw [mul_assoc,←mul_sum]
  have E (u:Fin b):(∑v:Fin (2*b),phase 4 (2*(z.2*(v.val:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v))=
     if Even z.2 then 2*∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v) else 0:=by
    exact (Fin.sum_univ_eq_sum_range (fun v:ℕ=>phase 4 (2*(z.2*(v:ℤ)))*PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) (2*b)).trans (P u)
  simp_rw [E]
  by_cases even:Even z.2
  · simp only [even,if_true,←mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun u:ℕ=>∑v∈range b,PowerfulEuclid.CoefficientGrowth.GaussianShells.twistPair b i j (PowerfulEuclid.CoefficientGrowth.GaussianShells.X b u) (PowerfulEuclid.CoefficientGrowth.GaussianShells.Y b v)) b,PowerfulEuclid.CoefficientGrowth.GaussianShells.pair_sum t T]
    change phase 4 z.1*(2*(∑v:ZMod b×ZMod b,jacChar b (v.1^2+v.2^2)*stdAddChar (i*v.1+j*v.2)))=_
    rw [odd_norm_fourier odd sq]
    have K4:4*(k:ZMod b)= -1:=by
      have A:((b:ℕ):ZMod b)=4*(k:ZMod b)+1:=by simpa using congrArg (fun v:ℕ=>(v:ZMod b)) eq
      rw [ZMod.natCast_self] at A
      linear_combination -A
    have unit:jacChar b (k:ZMod b)≠0:=by
      have A:=congrArg (jacChar b) K4
      rw [map_mul, jacChar_reflect (by omega),map_one] at A
      intro bad;rw [bad,mul_zero] at A;exact zero_ne_one A
    have unit2:jacChar b (k:ZMod b)^2=1:=by
      rw [jacChar_nat] at unit ⊢
      rcases jacobiSym.trichotomy (k:ℤ) b with g|g|g
      · exact (unit (by rw [g];norm_num)).elim
      · rw [g];norm_num
      · rw [g];norm_num
    have normId:i^2+j^2=(k:ZMod b)^2*((z.1^2+z.2^2:ℤ):ZMod b):=by dsimp [i,j];push_cast;ring
    rw [normId,map_mul,map_pow,unit2,one_mul]
  · simp [even]
theorem squarefree_twist_heat_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicHeat (jacChar b) s=((twistScale b/s)^2:ℝ)*periodicHeat (jacChar b) ((twistScale b)^2/s):=by
  let L:ℝ:=4*b
  let x:=L^2*s/Real.pi
  let u:=Real.pi/x
  let A:ℂ:=(L/x^2:ℝ)*(2*(b:ℂ))
  let P:=periodicHeat (jacChar b)
  have bp:0 < (b:ℝ):=by exact_mod_cast NeZero.pos b
  have lp:0<L:=by dsimp [L];positivity
  have xp:0<x:=by dsimp [x];positivity
  have up:0<u:=div_pos Real.pi_pos xp
  have orig:=periodic_heat_dual_sum b (jacChar b) sp
  have D:HasSum (fun z=>A*fourTerm b u z) (P s):=by
    apply orig.congr_fun
    intro z
    rw [squarefree_twist_residue_transform eq sq]
    change A*fourTerm b u z=(L/x^2:ℝ)*(-I*(z.1:ℂ))*(if Even z.2 then _ else 0)*(Real.exp _:ℝ)
    by_cases E:Even z.2
    · simp only [fourTerm,E,if_true,twistRaw]
      rw [show -Real.pi*((z.1:ℝ)^2+(z.2:ℝ)^2)*(1/x)= -u*((z.1:ℝ)^2+(z.2:ℝ)^2) by dsimp [u];ring]
      dsimp only [A]
      ring
    · simp [E,fourTerm]
  have Q:HasSum (primaryTerm b u) (P u):=primary_full_sum b up
  have DD:=D.add (flipX.hasSum_iff.mpr D)
  have QQ:=(Q.add (flipX.hasSum_iff.mpr Q)).mul_left (A*2)
  have num:P s+P s=(A*2)*(P u+P u):=by
    apply DD.unique
    apply QQ.congr_fun
    intro z
    change A*fourTerm b u z+A*fourTerm b u (flipX z)=A*2*(primaryTerm b u z+primaryTerm b u (flipX z))
    rw [←mul_add,folded_terms];ring
  have E:u=(twistScale b)^2/s:=by
    dsimp [u,x,L,twistScale];field_simp [sp.ne',bp.ne',Real.pi_ne_zero]
    <;> ring
  have scale:A*2=(((twistScale b/s)^2:ℝ):ℂ):=by
    dsimp [A,x,L,twistScale]
    push_cast
    have B:(b:ℂ)≠0:=by exact_mod_cast bp.ne'
    have Pi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    have S:(s:ℂ)≠0:=by exact_mod_cast sp.ne'
    field_simp [B,Pi,S]
    <;> ring
  rw [scale,E] at num
  change P s=_ at *
  linear_combination num/2
theorem squarefree_twist_primitive_reflection {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {s:ℝ} (sp:0<s):
    periodicPrimitive (jacChar b) s+periodicPrimitive (jacChar b) ((twistScale b)^2/s)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  let F:=fun s:ℝ=>P s+P (c^2/s)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have flat (s:ℝ) (sp:0<s):HasDerivAt F 0 s:=by
    have inv:HasDerivAt (fun x:ℝ=>c^2/x) (-(c/s)^2) s:=by
      simpa [Pi.div_def,div_pow,neg_div] using ((hasDerivAt_const s (c^2)).div (hasDerivAt_id s) sp.ne')
    have d:=(periodic_primitive_derivative (jacChar b) sp).add
      ((periodic_primitive_derivative (jacChar b) (div_pos (sq_pos_of_pos cp) sp)).scomp s inv)
    have v: -periodicHeat (jacChar b) s+(-(c/s)^2) • (-(periodicHeat (jacChar b) (c^2/s)))=0:=by
      rw [squarefree_twist_heat_fricke eq sq sp,Complex.real_smul,Complex.ofReal_neg]
      dsimp only [c];ring
    rw [←v];exact d
  have con:=isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun x hx=>(flat x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(flat x hx).deriv) sp cp
  change F s=2*P c
  rw [con]
  dsimp only [F]
  rw [show c^2/c=c by field_simp [cp.ne'],two_mul]

theorem squarefree_accelerated_twist_radial_value {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
   :
    radialValue (jacChar b)=2*periodicPrimitive (jacChar b) (twistScale b):=by
  let c:=twistScale b
  let P:=periodicPrimitive (jacChar b)
  have bp:0<(b:ℝ):=by exact_mod_cast NeZero.pos b
  have cp:0<c:=by dsimp [c,twistScale];positivity
  have inf:Tendsto (fun s:ℝ=>c^2/s) (𝓝[>] 0) atTop:=by
    simpa only [div_eq_mul_inv,Function.comp_def] using (tendsto_inv_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos cp))
  have R: Tendsto (fun _:ℝ=>2*P c) (𝓝[>] 0) (𝓝 (2*P c)):=tendsto_const_nhds
  have Z:=R.sub ((periodic_zero_at_infinity (jacChar b)).comp inf)
  rw [sub_zero] at Z
  apply tendsto_nhds_unique (primitive_at_cusp (jacChar b))
  apply Z.congr'
  filter_upwards [self_mem_nhdsWithin] with s sp
  change 2*P c-P (c^2/s)=P s
  exact sub_eq_iff_eq_add.mpr (squarefree_twist_primitive_reflection eq sq sp).symm
end PowerfulEuclid.CoefficientGrowth.GaussianShells
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Filter Topology Finset PowerfulEuclid.TwistSymbols

theorem squarefree_ordinary_to_fricke {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {L:ℂ}
    (ord:Tendsto (fun k=>∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n) atTop (𝓝 L)):
    L=2*∑'n:ℕ,(jacobiSym (n:ℤ) b:ℂ)*seriesTerm n*(Real.exp (-(Real.pi/(4*b))*(n:ℝ)):ℝ):=by
  let r:=fun m:ℕ=>(m:ℝ)/(m+1)
  have R:Tendsto r atTop (𝓝[<] (1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_natCast_div_add_atTop (1:ℝ),Eventually.of_forall (fun m=>?_)⟩
    exact (div_lt_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
  have A:=(Complex.tendsto_tsum_powerSeries_nhdsWithin_lt ord).comp (Filter.tendsto_map.comp R)
  have E:L=radialValue (jacChar b):=by
    apply tendsto_nhds_unique A
    apply (all_radial_cusps (jacChar b)).congr
    intro m
    apply tsum_congr;intro n
    simp [jacChar_nat,r]
  rw [E,squarefree_accelerated_twist_radial_value eq sq]
  congr 1
  apply tsum_congr;intro n
  simp [periodicPrimitive,twistScale,heatCoeff,seriesTerm,jacChar_nat,mul_assoc]
end PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.CoefficientGrowth PowerfulEuclid.CoefficientGrowth.GaussianShells Filter Topology
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1:=by
  intro b bp sq res L ord
  letI:NeZero b:=⟨bp.ne'⟩
  exact squarefree_ordinary_to_fricke (k:=b/4) (by omega) sq ord
