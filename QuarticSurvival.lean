import QuarticShellRecurrence
namespace PowerfulEuclid.EqualityCase

def survival (p e:ℕ):ℚ:=(allNumber p e:ℚ)/(p:ℚ)^(2*e)
def truncatedMean (p:ℕ):ℕ→ℚ
  | 0=>0
  | n+1=>truncatedMean p n+survival p (n+1)
def inversePrime (p:ℕ):ℚ:=(p:ℚ)⁻¹

private theorem primitive_rat {p:ℕ} (hp:p.Prime) (k:ℕ):
    (primitiveNumber p (k+2):ℚ)=(nonsingularRoots p:ℚ)*(p:ℚ)^(k+1)*((p:ℚ)-1):=by
  exact_mod_cast primitive_from_two hp k

theorem survival_step {p:ℕ} (hp:p.Prime) (n:ℕ):
    survival p (n+4)=inversePrime p^2*survival p n+
      (nonsingularRoots p:ℚ)*(1-inversePrime p)*inversePrime p^(n+4):=by
  have pos:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  unfold survival inversePrime
  rw [allNumber,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,show n+4=(n+2)+2 by omega,primitive_rat hp]
  simp only [Nat.mul_add,pow_add,pow_mul,inv_pow]
  field_simp
  ring

private theorem four_odd {p:ℕ} (hp:p.Prime) (odd:p≠2):
    truncatedMean p 4=4*inversePrime p^2+(nonsingularRoots p:ℚ)*inversePrime p*(1-inversePrime p^4):=by
  have pos:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  have one:(primitiveNumber p 1:ℚ)=(nonsingularRoots p:ℚ)*((p:ℚ)-1):=by exact_mod_cast primitive_one_odd hp odd
  have a:=primitive_rat hp 0
  have b:=primitive_rat hp 1
  have c:=primitive_rat hp 2
  norm_num at a b c
  simp only [truncatedMean,survival,allNumber,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,one,a,b,c,inversePrime]
  norm_num
  field_simp
  ring

theorem mean_step_odd {p:ℕ} (hp:p.Prime) (odd:p≠2) (n:ℕ):
    truncatedMean p (n+4)=inversePrime p^2*(4+truncatedMean p n)+
      (nonsingularRoots p:ℚ)*inversePrime p*(1-inversePrime p^(n+4)):=by
  induction n with
  | zero=>simpa [truncatedMean,mul_comm] using four_odd hp odd
  | succ n ih=>
    rw [show n+1+4=(n+4)+1 by omega,truncatedMean,ih,
      show n+4+1=(n+1)+4 by omega,survival_step hp,truncatedMean]
    simp only [pow_add,pow_one]
    ring

theorem mean_step_two (n:ℕ):truncatedMean 2 (n+4)=(5+truncatedMean 2 n)/4:=by
  induction n with
  | zero=>decide +kernel
  | succ n ih=>
    rw [show n+1+4=(n+4)+1 by omega,truncatedMean,ih,
      show n+4+1=(n+1)+4 by omega,survival_step (by decide : (2:ℕ).Prime),truncatedMean]
    norm_num [nonsingularRoots,inversePrime]
    ring

#print axioms survival_step
#print axioms mean_step_odd
#print axioms mean_step_two
end PowerfulEuclid.EqualityCase

