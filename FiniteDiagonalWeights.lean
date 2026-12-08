import DiagonalPrimeObstructions
import PrincipalPrimeDescent
namespace PowerfulEuclid.CongruentFilter

structure Weights where
  a:ℕ
  b:ℕ
  c:ℕ
  d:ℕ
deriving DecidableEq, Repr

def factorPairs (n:ℕ):List (ℕ×ℕ):=
  (((List.range n).map (·+1)).filter (·∣n)).map fun d=>(d,n/d)

theorem pair_mem {n a b:ℕ} (np:0<n) (eq:a*b=n):(a,b)∈factorPairs n:=by
  have d:a∣n:=⟨b,eq.symm⟩
  have ap:0<a:=Nat.pos_of_ne_zero (by rintro rfl;simp at eq;omega)
  have limit:=Nat.le_of_dvd np d
  apply List.mem_map.mpr
  refine ⟨a,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true d⟩,?_⟩
  rw [←eq,Nat.mul_div_cancel_left _ ap]

def kernelWeights (n:ℕ):List Weights:=(factorPairs n).flatMap fun (a,t)=>
  (factorPairs t).flatMap fun (b,u)=>(factorPairs u).map fun (c,d)=>⟨a,b,c,d⟩

theorem weights_mem {n a b c d:ℕ} (np:0<n) (eq:a*b*c*d=n):⟨a,b,c,d⟩∈kernelWeights n:=by
  have pos:a*b*c*d>0:=eq ▸ np
  have bp:b>0:=Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right pos))
  have cp:c>0:=Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right pos)
  have dp:d>0:=Nat.pos_of_mul_pos_left pos
  apply List.mem_flatMap.mpr
  refine ⟨(a,b*c*d),pair_mem np (by simpa [mul_assoc] using eq),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b,c*d),pair_mem (by positivity) (by ring),?_⟩
  exact List.mem_map.mpr ⟨(c,d),pair_mem (by positivity) rfl,rfl⟩

def squareClasses (m a:ℕ):List ℕ:=(List.range m).map fun t=>a*t^2%m

theorem class_mem {m a x n:ℕ} (modPos : 0 < m) (h:a*x^2=n):n%m∈squareClasses m a:=by
  refine List.mem_map.mpr ⟨x%m,List.mem_range.mpr (Nat.mod_lt _ modPos),?_⟩
  have X:Nat.ModEq m (x%m) x:=by change (x%m)%m=x%m;simp
  exact h ▸ (Nat.ModEq.refl a).mul (X.pow 2)

def locallyPossible (m:ℕ) (W:Weights):Bool:=
  let as:=squareClasses m W.a
  let bs:=squareClasses m W.b
  let cs:=squareClasses m W.c
  let ds:=squareClasses m W.d
  as.any fun u=>bs.any fun v=>
    decide ((u≠0 ∨ v≠0) ∧ (m≠8 ∨ (u+v)%2=1)) &&
      cs.any (fun c=>(u+c)%m==v) && ds.contains ((u+v)%m)

theorem locally_possible {m u v x y z w:ℕ} {W:Weights} (modPos : 1 < m)
    (uv:u<v) (co:u.Coprime v) (odd:(v+u)%2=1)
    (a:W.a*x^2=u) (b:W.b*y^2=v) (c:W.c*z^2=v-u) (d:W.d*w^2=v+u):
    locallyPossible m W=true:=by
  have M:0 < m:=by omega
  apply List.any_eq_true.mpr
  refine ⟨u%m,class_mem M a,List.any_eq_true.mpr ⟨v%m,class_mem M b,?_⟩⟩
  have nz:u%m≠0 ∨ v%m≠0:=by
    by_contra! no
    have g:=Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero no.1) (Nat.dvd_of_mod_eq_zero no.2)
    rw [show u.gcd v=1 from co,Nat.dvd_one] at g
    omega
  have parity:m≠8 ∨ (u%m+v%m)%2=1:=by
    by_cases h:m=8
    · subst m; exact Or.inr (by omega)
    · exact Or.inl h
  have U:Nat.ModEq m (u%m) u:=by change (u%m)%m=u%m;simp
  have V:Nat.ModEq m (v%m) v:=by change (v%m)%m=v%m;simp
  have C:Nat.ModEq m ((v-u)%m) (v-u):=by change ((v-u)%m)%m=(v-u)%m;simp
  have left:(u%m+(v-u)%m)%m=v%m:=by simpa only [Nat.ModEq,Nat.add_sub_of_le uv.le] using U.add C
  have right:(u%m+v%m)%m=(v+u)%m:=by simpa only [Nat.ModEq,add_comm v u] using U.add V
  simp only [Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨⟨decide_eq_true ⟨nz,parity⟩,List.any_eq_true.mpr ⟨(v-u)%m,class_mem M c,beq_iff_eq.mpr left⟩⟩,right.symm ▸ class_mem M d⟩

def principalWeights (b:ℕ):List Weights:=[⟨2*b,1,1,1⟩,⟨2,b,1,1⟩,⟨2,1,b,1⟩,⟨2,1,1,b⟩]

def concentrated (b q:ℕ):Bool:=(kernelWeights (2*b)).all fun W=>
  !locallyPossible 8 W || !locallyPossible q W || (principalWeights b).contains W

#print axioms locally_possible
#print axioms weights_mem
end PowerfulEuclid.CongruentFilter

