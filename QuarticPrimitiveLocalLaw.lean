import QuarticPrimeBoxDistribution
namespace PowerfulEuclid.EqualityCase

def primitiveAt (p x y:ℕ):Prop:=¬(p∣x ∧ p∣y)

def multipleResidues (p:ℕ) (pos:0<p):{x:Fin (p^2) // p∣x.val} ≃ Fin p where
  toFun x:=⟨x.val.val/p,(Nat.div_lt_iff_lt_mul pos).mpr (by simpa [pow_two] using x.val.isLt)⟩
  invFun x:=⟨⟨p*x.val,by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left x.isLt pos⟩,dvd_mul_right ..⟩
  left_inv x:=Subtype.ext (Fin.ext (Nat.mul_div_cancel' x.property))
  right_inv x:=Fin.ext (Nat.mul_div_cancel_left _ pos)

theorem both_multiple_census (p:ℕ) (pos:0<p):
    Nat.card (Census (p^2) (fun x y=>p∣x ∧ p∣y))=p^2:=by
  let T:={x:Fin (p^2) // p∣x.val}
  let E:Census (p^2) (fun x y=>p∣x ∧ p∣y) ≃ T × T:={
    toFun:=fun z=>(⟨z.val.1,z.2.1⟩,⟨z.val.2,z.2.2⟩)
    invFun:=fun z=>⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  rw [Nat.card_congr (E.trans ((multipleResidues p pos).prodCongr (multipleResidues p pos))),Nat.card_prod,Nat.card_fin,pow_two]

theorem local_primitive_card {p:ℕ} (pos:0<p):Nat.card (Census (p^2) (primitiveAt p))=p^4-p^2:=by
  have eq:=census_complements (p^2) (fun x y=>p∣x ∧ p∣y)
  rw [both_multiple_census _ pos,←pow_mul,show 2*2=4 by decide] at eq
  change Nat.card (Census (p^2) (fun x y=>¬(p∣x ∧ p∣y)))=_
  omega

theorem singleton_primitive_at {p x y:ℕ} (q:depthIs p 1 x y):primitiveAt p x y:=by
  rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
  apply q.2
  exact ⟨p^2*(a^4+b^4),by ring⟩

theorem primitive_at_stable (p:ℕ):Stable (p^2) (primitiveAt p):=by
  intro x y a b h j
  apply not_congr
  exact and_congr (h.dvd_iff (dvd_pow_self _ (by decide))) (j.dvd_iff (dvd_pow_self _ (by decide)))

def primitiveTagged (p:ℕ) (b:Bool) (x y:ℕ):Prop:=primitiveAt p x y ∧ taggedSingleton p b x y

theorem primitive_tagged_count {p:ℕ} (hp:splitPrime p) (b:Bool):
    Nat.card (Census (p^2) (primitiveTagged p b))=
    (if b then hitMass p else (p^4-p^2)-hitMass p):=by
  classical
  let S:=Census (p^2) (primitiveAt p)
  let P:=fun z:S=>depthIs p 1 z.val.1.val z.val.2.val
  let H:Subtype P ≃ Census (p^2) (depthIs p 1):={
    toFun:=fun z=>⟨z.val.val,z.property⟩
    invFun:=fun z=>⟨⟨z.val,singleton_primitive_at z.property⟩,z.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  let joint (b:Bool):{z:S // taggedSingleton p b z.val.1.val z.val.2.val} ≃ Census (p^2) (primitiveTagged p b):={
    toFun:=fun z=>⟨z.val.val,z.val.property,z.property⟩
    invFun:=fun z=>⟨⟨z.val,z.property.1⟩,z.property.2⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have hit:Nat.card (Subtype P)=hitMass p:=(Nat.card_congr H).trans (single_count hp)
  cases b
  · rw [←Nat.card_congr (joint false)]
    have eq:=Nat.card_congr (Equiv.sumCompl P)
    rw [Nat.card_sum,hit,local_primitive_card hp.1.pos] at eq
    change Nat.card {z:S // ¬P z}=_
    simp only [Bool.false_eq_true,if_false]
    omega
  · exact (Nat.card_congr (joint true)).symm.trans hit

#print axioms local_primitive_card
#print axioms primitive_tagged_count
end PowerfulEuclid.EqualityCase

