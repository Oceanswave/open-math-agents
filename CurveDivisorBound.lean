import CurvePrimeHasseBound
namespace PowerfulEuclid.CoefficientGrowth
open Complex ArithmeticFunction Finset

theorem frobenius_roots (a:ℤ) (p:ℕ) (bound:‖(a:ℂ)‖≤2*Real.sqrt p):
    ∃u v:ℂ,u+v=a ∧ u*v=p ∧ ‖u‖=Real.sqrt p ∧ ‖v‖=Real.sqrt p:=by
  rw [Complex.norm_intCast] at bound
  let x:ℝ:=(a:ℝ)/2
  let y:=Real.sqrt ((p:ℝ)-x^2)
  obtain ⟨L,H⟩:=abs_le.mp bound
  have non:0≤(p:ℝ)-x^2:=by
    dsimp only [x]
    nlinarith only [mul_nonneg (sub_nonneg.mpr H) (show 0≤2*Real.sqrt p+(a:ℝ) by linarith only [L]),Real.sq_sqrt (Nat.cast_nonneg p)]
  have circle:x^2+y^2=(p:ℝ):=by dsimp only [y];rw [Real.sq_sqrt non];ring
  refine ⟨⟨x,y⟩,⟨x,-y⟩,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [x] <;> ring
  · apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> nlinarith only [circle]
  all_goals apply Eq.symm;apply (Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg _)).mpr
  all_goals rw [Complex.sq_norm,Complex.normSq_apply];dsimp;nlinarith only [circle]

theorem recurrence_square_root (a:ℤ) (p:ℕ) (bound:‖(a:ℂ)‖≤2*Real.sqrt p) (e:ℕ):
    ‖(recurrence a p e:ℂ)‖≤(e+1:ℝ)*(Real.sqrt p)^e:=by
  obtain ⟨u,v,add,mul,U,V⟩:=frobenius_roots a p bound
  let A:=fun k:ℕ=>(recurrence a p k:ℂ)
  have step (k:ℕ):A (k+1)=u*A k+v^(k+1):=by
    induction k with
    | zero=>simpa [A,recurrence] using add.symm
    | succ k ih=>
      have eq:A (k+2)=(a:ℂ)*A (k+1)-(p:ℂ)*A k:=by simp [A,recurrence]
      rw [eq,←add,←mul,ih,show v^(k+1+1)=v^(k+1)*v by ring]
      ring
  change ‖A e‖≤_
  induction e with
  | zero=>simp [A,recurrence]
  | succ e ih=>
    rw [step]
    calc
      _ ≤ ‖u*A e‖+‖v^(e+1)‖:=norm_add_le .. 
      _ ≤ Real.sqrt p*((e+1:ℝ)*(Real.sqrt p)^e)+(Real.sqrt p)^(e+1):=by
        rw [norm_mul,norm_pow,U,V]
        exact add_le_add (mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg _)) le_rfl
      _ = _:=by push_cast;ring

theorem curve_power_sqrt (p:ℕ) (hp:p.Prime) (e:ℕ):
    ‖((baseCurve ℚ).LFunction (p^e):ℂ)‖≤(e+1:ℝ)*Real.sqrt (p^e:ℕ):=by
  by_cases two:p=2
  · subst p
    cases e with
    | zero=>simp [(curve_multiplicative _).map_one]
    | succ e=>rw [two_powers_zero _ (by omega),Int.cast_zero,norm_zero];positivity
  rw [powers_arithmetic p hp,tracePower,if_neg two,pair_recurrence,Nat.cast_pow]
  have sq:∀k:ℕ,Real.sqrt ((p:ℝ)^k)=(Real.sqrt p)^k:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [sq]
  exact recurrence_square_root _ _ (arithmetic_hasse p hp two) _

theorem curve_divisor_bound (n:ℕ):
    ‖((baseCurve ℚ).LFunction n:ℂ)‖≤(n.divisors.card:ℝ)*Real.sqrt n:=by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp pos=>
    rw [←sigma_zero_apply,sigma_zero_apply_prime_pow hp,Nat.cast_add,Nat.cast_one]
    exact curve_power_sqrt p hp e
  | zero=>simp
  | one=>simp [(curve_multiplicative _).map_one]
  | coprime a b ha hb ab L R=>
    rw [(curve_multiplicative _).map_mul_of_coprime ab,Int.cast_mul,norm_mul,ab.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
    exact (mul_le_mul L R (norm_nonneg _) (by positivity)).trans_eq (by ring)
#print axioms frobenius_roots
#print axioms curve_power_sqrt
#print axioms curve_divisor_bound
end PowerfulEuclid.CoefficientGrowth
