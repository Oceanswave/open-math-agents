import QuarticSingletonDistribution
namespace PowerfulEuclid.EqualityCase
open Polynomial Finset
open scoped Polynomial

def hitMass (p:ℕ):ℕ:=4*p*(p-1)^2
noncomputable def hitRate (p:ℕ):ℚ:=(hitMass p:ℚ)/(p:ℚ)^4

theorem local_mass_partition {p:ℕ} (hp:splitPrime p):localGood p+hitMass p=p^4:=by
  have bound:hitMass p≤p^4:=by
    have prime:=hp.1.two_le
    have split:p%8=1:=(ZMod.natCast_eq_natCast_iff' p 1 8).mp (by simpa using hp.2)
    calc hitMass p≤p*p*p^2:=Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
         _=p^4:=by ring
  exact Nat.sub_add_cancel bound

noncomputable def bernoulliProduct (s:List ℕ):ℚ[X]:=
  (s.map (fun p=> C (1-hitRate p)+C (hitRate p)*X)).prod
noncomputable def primeMean (s:List ℕ):ℚ:=(s.map hitRate).sum
noncomputable def primeVariance (s:List ℕ):ℚ:=(s.map (fun p=>hitRate p*(1-hitRate p))).sum

theorem normalized_generating (s:List ℕ) (nd:s.Nodup) (all_:∀p∈s,splitPrime p):
    (∑z:Fin (sieveMod s) × Fin (sieveMod s),(X:ℚ[X])^(hitSum s z.1.val z.2.val))=
    C ((sieveMod s:ℚ)^2)*bernoulliProduct s:=by
  rw [generating_product s nd all_]
  induction s with
  | nil=>simp [sieveMod,bernoulliProduct]
  | cons p ps ih=>
    have hp:=all_ _ List.mem_cons_self
    have high:(p:ℚ)≠0:=by exact_mod_cast hp.1.ne_zero
    have local_:(localGood p:ℚ)+(hitMass p:ℚ)=(p:ℚ)^4:=by exact_mod_cast local_mass_partition hp
    have norm_:(p:ℚ)^4*(hitRate p)=hitMass p:=by unfold hitRate;field_simp
    have head:((localGood p:ℕ):ℚ[X])+((hitMass p:ℕ):ℚ[X])*X=
        C ((p:ℚ)^4)*(C (1-hitRate p)+C (hitRate p)*X):=by
      rw [mul_add,←mul_assoc,←map_mul,←map_mul,norm_]
      rw [show (p:ℚ)^4*(1-hitRate p)=(localGood p:ℚ) by linarith only [local_,norm_,mul_sub ((p:ℚ)^4) 1 (hitRate p)]]
      simp
    have R:=ih (List.nodup_cons.mp nd).2 (fun q h=>all_ _ (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.prod_cons,sieveMod,bernoulliProduct] at R ⊢
    rw [show (4*p*(p-1)^2)=hitMass p by rfl,head,R]
    rw [Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul,show 2*2=4 by decide,map_mul]
    ring

theorem product_moments (s:List ℕ):
    let P:=bernoulliProduct s
    P.eval 1=1 ∧ P.derivative.eval 1=primeMean s ∧
      P.derivative.derivative.eval 1=primeVariance s+(primeMean s)^2-primeMean s:=by
  induction s with
  | nil=>simp [bernoulliProduct,primeMean,primeVariance]
  | cons p ps ih=>
    obtain ⟨one,d,dd⟩:=ih
    let r:=hitRate p
    let Q:=C (1-r)+C r*X
    have val:Q.eval 1=1:=by simp [Q]
    have diff:Q.derivative=C r:=by simp [Q,derivative_add]
    have recurrence:bernoulliProduct (p::ps)=Q*bernoulliProduct ps:=rfl
    change _ ∧ _ ∧ _
    simp only [recurrence,derivative_mul,derivative_add,diff,derivative_C,eval_add,eval_mul,eval_C,zero_mul,one_mul,zero_add,val,one,d,dd,mul_one]
    simp [primeMean,primeVariance,r] <;> ring

#print axioms normalized_generating
#print axioms product_moments
end PowerfulEuclid.EqualityCase

