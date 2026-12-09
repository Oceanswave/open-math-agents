import LocalEllipticEulerBounds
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
#print axioms prime_euler_coeff
end PowerfulEuclid.CoefficientGrowth

