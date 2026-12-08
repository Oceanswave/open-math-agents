import Mathlib
namespace PowerfulEuclid.CongruentFilter

/-- Products of primes congruent to ±1 modulo eight have square congruent to one modulo sixteen. -/
theorem square_residue_of_factors {n:ℕ} (nz:n≠0)
    (h:∀q:ℕ,q.Prime → q∣n → q%8=1 ∨ q%8=7):n^2%16=1:=by
  have one (a:ℕ) (ha:a%8=1 ∨ a%8=7):a^2%16=1:=by
    rw [pow_two,Nat.mul_mod]
    have b:=Nat.mod_lt a (by decide : 0<16)
    have bits:a%16%8=a%8:=by omega
    interval_cases a%16 <;> omega
  have prod (l:List ℕ) (all:∀a∈l,a^2%16=1):l.prod^2%16=1:=by
    induction l with
    | nil=>decide
    | cons a l ih=>
      rw [List.prod_cons,mul_pow,Nat.mul_mod,all a (by simp),ih (fun v hv=>all v (List.mem_cons_of_mem _ hv))]
  rw [←Nat.prod_primeFactorsList nz]
  exact prod _ (fun q hq=>one q (h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)))

theorem quartic_sum_mod_sixteen {u v p x:ℕ} (co:u.Coprime v) (op:(u+v)%2=1)
    (xp:0<x) (eq:u^4+v^4=p*x^2):p%16=1:=by
  have odd:u^4%2+v^4%2=1:=by
    rw [Nat.pow_mod u,Nat.pow_mod v]
    rcases Nat.mod_two_eq_zero_or_one u with e|e <;> rcases Nat.mod_two_eq_zero_or_one v with d|d <;> simp [e,d] <;> omega
  have xmod:=square_residue_of_factors xp.ne' (fun q prime div=>by
    have two:q≠2:=by
      rintro rfl
      have d:2∣p*x^2:=dvd_mul_of_dvd_right (dvd_pow div (by decide)) _
      rw [←eq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod] at d
      omega
    let:Fact q.Prime:=⟨prime⟩
    apply (ZMod.exists_sq_eq_two_iff two).mp
    have Z:(x:ZMod q)=0:=(ZMod.natCast_eq_zero_iff ..).mpr div
    have Q:(u:ZMod q)^4+v^4=0:=by
      have e:=congrArg (fun k:ℕ=>(k:ZMod q)) eq
      push_cast at e;simpa [Z] using e
    have V:(v:ZMod q)≠0:=by
      intro h
      have U:(u:ZMod q)=0:=by simpa [h] using Q
      have g:=Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp U) ((ZMod.natCast_eq_zero_iff ..).mp h)
      rw [show u.gcd v=1 from co,Nat.dvd_one] at g
      exact prime.ne_one g
    let t:ZMod q:=(u:ZMod q)/v
    have T:t^4 = -1:=by dsimp[t];field_simp [V];linear_combination Q
    have nz:t≠0:=by rintro z;rw [z] at T;simp at T
    refine ⟨t+1/t,?_⟩
    field_simp [nz];linear_combination -T)
  have left:u^4%16+v^4%16=1:=by
    have bit (n:ℕ):n^4%16=n%2:=by
      rw [Nat.pow_mod]
      have a:=Nat.mod_lt n (by decide : 0<16)
      have b:n%16%2=n%2:=by omega
      interval_cases n%16 <;> omega
    rw [bit,bit];omega
  have check:=congrArg (fun t:ℕ=>t%16) eq
  change (u^4+v^4)%16=(p*x^2)%16 at check
  rw [Nat.add_mod,Nat.mul_mod,xmod,Nat.mul_one,Nat.mod_mod] at check
  omega

#print axioms square_residue_of_factors
#print axioms quartic_sum_mod_sixteen
end PowerfulEuclid.CongruentFilter
