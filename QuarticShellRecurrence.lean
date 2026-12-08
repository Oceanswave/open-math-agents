import ExactQuarticValuations
namespace PowerfulEuclid.EqualityCase

def nonsingularRoots (p:ℕ):ℕ:=if p%8=1 then 4 else 0
noncomputable def exactCountZ (p e:ℕ):ℤ:=Nat.card (ExactQuartic p e)

theorem exact_count_z {p:ℕ} (hp:p.Prime) (e:ℕ):
    exactCountZ p e=(p:ℤ)^2*(allNumber p e:ℕ)-(allNumber p (e+1):ℕ):=by
  have h:=valuation_partition p e hp
  have eq:(Nat.card (ExactQuartic p e):ℤ)+(allNumber p (e+1):ℕ)=(p:ℤ)^2*(allNumber p e:ℕ):=by exact_mod_cast h
  unfold exactCountZ;omega

theorem primitive_from_two {p:ℕ} (hp:p.Prime) (e:ℕ):
    (primitiveNumber p (e+2):ℤ)=(nonsingularRoots p:ℤ)*(p:ℤ)^(e+1)*((p:ℤ)-1):=by
  have roots:rootNumber p (e+2)=nonsingularRoots p:=by
    by_cases h:p=2
    · subst p;simp [rootNumber,nonsingularRoots]
    · simp [rootNumber,nonsingularRoots,h]
  unfold primitiveNumber
  rw [roots,show e+2-1=e+1 by omega]
  push_cast [Nat.cast_sub (show 1≤p from hp.pos)]
  ring

theorem shell_step {p:ℕ} (hp:p.Prime) (e:ℕ):
    exactCountZ p (e+4)=(p:ℤ)^6*exactCountZ p e+
      (nonsingularRoots p:ℤ)*(p:ℤ)^(e+4)*((p:ℤ)-1)^2:=by
  rw [exact_count_z hp,exact_count_z hp,allNumber,show e+4+1=(e+1)+4 by omega,allNumber]
  push_cast
  rw [show e+4=(e+2)+2 by omega,primitive_from_two hp,show e+1+4=(e+3)+2 by omega,primitive_from_two hp]
  simp only [pow_add]
  ring

theorem primitive_one_odd {p:ℕ} (hp:p.Prime) (odd:p≠2):
    (primitiveNumber p 1:ℤ)=(nonsingularRoots p:ℤ)*((p:ℤ)-1):=by
  simp [primitiveNumber,rootNumber,nonsingularRoots,odd,Nat.cast_sub (show 1≤p from hp.pos)]

theorem odd_shell_initial {p:ℕ} (hp:p.Prime) (odd:p≠2):
    exactCountZ p 0=(p:ℤ)^2-1-(nonsingularRoots p:ℤ)*((p:ℤ)-1) ∧
    ∀ e:ℕ,e<3 → exactCountZ p (e+1)=(nonsingularRoots p:ℤ)*(p:ℤ)^(e+1)*((p:ℤ)-1)^2:=by
  have a:=primitive_from_two hp 0
  have b:=primitive_from_two hp 1
  have c:=primitive_from_two hp 2
  have d:=primitive_one_odd hp odd
  norm_num at a b c
  constructor
  · rw [exact_count_z hp];simp only [allNumber,Nat.cast_add,Nat.cast_one,d];ring
  · intro e h
    interval_cases e <;> rw [exact_count_z hp] <;>
      norm_num [allNumber,Nat.cast_add,Nat.cast_pow,d,a,b,c] <;> ring

theorem two_shell_initial:exactCountZ 2 0=2 ∧ exactCountZ 2 1=4 ∧ exactCountZ 2 2=0 ∧ exactCountZ 2 3=0:=by
  simp only [exact_count_z (by decide : (2:ℕ).Prime)]
  decide +kernel

#print axioms shell_step
#print axioms odd_shell_initial
#print axioms two_shell_initial
end PowerfulEuclid.EqualityCase

