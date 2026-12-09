import ArithmeticCurveCoefficients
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
#print axioms trace_strict_bound
#print axioms strict_prime_power_bound
#print axioms linear_growth
end PowerfulEuclid.CoefficientGrowth
