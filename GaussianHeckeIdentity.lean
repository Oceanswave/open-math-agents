import GaussianShellRecurrences
open private PowerfulEuclid.CoefficientGrowth.nonzero_second PowerfulEuclid.CoefficientGrowth.second_even from UniqueSplitTraceCoordinate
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

#print axioms odd_hecke
#print axioms odd_power_mul
#print axioms lattice_coefficient
end PowerfulEuclid.CoefficientGrowth.GaussianShells
