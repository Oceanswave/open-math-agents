import QuartetsInPrimeField
import SplitPrimeJacobiTrace
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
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

#print axioms split_character_sum_mod_eight
end PowerfulEuclid.CoefficientGrowth
