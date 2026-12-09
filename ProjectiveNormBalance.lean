import BinaryJacobiFourier
namespace PowerfulEuclid.TwistSymbols
open Finset

private def hyperUnits (K:Type*) [Field K] (two:(2:K)≠0):
    {z:K×K // z.2^2=z.1^2+1} ≃ Kˣ where
  toFun z:=⟨z.val.2-z.val.1,z.val.2+z.val.1,by linear_combination z.property,by linear_combination z.property⟩
  invFun w:=⟨(((↑w⁻¹:K)-(w:K))/2,((w:K)+(↑w⁻¹:K))/2),by
    change ((↑w+(↑w⁻¹:K))/2)^2=(((↑w⁻¹:K)-↑w)/2)^2+1
    field_simp
    have one_:(w:K)*(↑w⁻¹:K)=1:=w.mul_inv
    linear_combination 4*one_⟩
  left_inv:=by
    rintro ⟨⟨x,y⟩,h⟩
    apply Subtype.ext
    apply Prod.ext
    · change ((y+x)-(y-x))/2=x
      field_simp;ring
    · change ((y-x)+(y+x))/2=y
      field_simp;ring
  right_inv:=by
    intro w
    apply Units.ext
    change ((w:K)+(↑w⁻¹:K))/2-((↑w⁻¹:K)-(w:K))/2=(w:K)
    field_simp;ring

theorem norm_direction_balance (K:Type*) [Field K] [Fintype K] [DecidableEq K]
    (odd:ringChar K≠2) (two:(2:K)≠0):∑x:K,quadraticChar K (x^2+1)= -1:=by
  classical
  let e:(Σx:K,{y:K // y^2=x^2+1})≃{z:K×K // z.2^2=z.1^2+1}:={
    toFun:=fun z=>⟨(z.1,z.2.val),z.2.property⟩
    invFun:=fun z=>⟨z.val.1,⟨z.val.2,z.property⟩⟩
    left_inv:=by rintro ⟨x,⟨y,h⟩⟩;rfl
    right_inv:=by rintro ⟨⟨x,y⟩,h⟩;rfl}
  have c:=Fintype.card_congr (e.trans (hyperUnits K two))
  rw [Fintype.card_sigma,Fintype.card_units] at c
  have p:=Fintype.card_pos (α:=K)
  have C:(∑x:K,(Fintype.card {y:K // y^2=x^2+1}:ℤ))=(Fintype.card K:ℤ)-1:=by
    have h:(∑x:K,Fintype.card {y:K // y^2=x^2+1})+1=Fintype.card K:=by omega
    have h':(∑x:K,(Fintype.card {y:K // y^2=x^2+1}:ℤ))+1=Fintype.card K:=by exact_mod_cast h
    omega
  have V (x:K):(Fintype.card {y:K // y^2=x^2+1}:ℤ)=quadraticChar K (x^2+1)+1:=by
    have V:=quadraticChar_card_sqrts odd (x^2+1)
    rw [Set.toFinset_card,←Nat.card_eq_fintype_card] at V
    rw [←Nat.card_eq_fintype_card]
    exact V
  simp_rw [V] at C
  rw [sum_add_distrib] at C
  have c1:(∑_:K,(1:ℤ))=Fintype.card K:=by simp
  rw [c1] at C
  omega
#print axioms norm_direction_balance
end PowerfulEuclid.TwistSymbols
