import ExactQuarticValuations
namespace PowerfulEuclid.EqualityCase
abbrev Census (m:ℕ) (P:ℕ→ℕ→Prop):={z:Fin m × Fin m // P z.1.val z.2.val}
def Stable (m:ℕ) (P:ℕ→ℕ→Prop):Prop:=∀ {x y u v:ℕ},x≡u [MOD m] → y≡v [MOD m] → (P x y ↔ P u v)

def naturalCRT {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n):Fin (m*n) ≃ Fin m × Fin n:=by
  let up:=fun (a:Fin m) (b:Fin n)=>(⟨(Nat.chineseRemainder co a.val b.val).val,Nat.chineseRemainder_lt_mul co a.val b.val mp.ne' np.ne'⟩:Fin (m*n))
  refine { toFun:=fun x=>(⟨x.val%m,Nat.mod_lt _ mp⟩,⟨x.val%n,Nat.mod_lt _ np⟩),invFun:=fun v=>up v.1 v.2,left_inv:=?_,right_inv:=?_ }
  · intro x;apply Fin.ext
    have h:=Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq x.val m).symm (Nat.mod_modEq x.val n).symm
    exact h.symm.eq_of_lt_of_lt (Nat.chineseRemainder_lt_mul co (x.val%m) (x.val%n) mp.ne' np.ne') x.isLt
  · rintro ⟨a,b⟩
    apply Prod.ext <;> apply Fin.ext
    · have h:=(Nat.chineseRemainder co a.val b.val).property.1
      change (Nat.chineseRemainder co a.val b.val).val%m=a.val
      exact Eq.trans (show (Nat.chineseRemainder co a.val b.val).val%m=a.val%m from h) (Nat.mod_eq_of_lt a.isLt)
    · have h:=(Nat.chineseRemainder co a.val b.val).property.2
      change (Nat.chineseRemainder co a.val b.val).val%n=b.val
      exact Eq.trans (show (Nat.chineseRemainder co a.val b.val).val%n=b.val%n from h) (Nat.mod_eq_of_lt b.isLt)

theorem census_mul {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n)
    {P Q:ℕ→ℕ→Prop} (ps:Stable m P) (qs:Stable n Q):
    Nat.card (Census (m*n) (fun x y=>P x y ∧ Q x y))=Nat.card (Census m P)*Nat.card (Census n Q):=by
  let E:=naturalCRT mp np co
  let F:Fin (m*n) × Fin (m*n) ≃ (Fin m × Fin m) × (Fin n × Fin n):=
    (E.prodCongr E).trans (Equiv.prodProdProdComm ..)
  have ok (z:Fin (m*n) × Fin (m*n)):
      (P z.1.val z.2.val ∧ Q z.1.val z.2.val) ↔ (P (F z).1.1.val (F z).1.2.val ∧ Q (F z).2.1.val (F z).2.2.val):=by
    exact and_congr (ps (Nat.mod_modEq _ m).symm (Nat.mod_modEq _ m).symm) (qs (Nat.mod_modEq _ n).symm (Nat.mod_modEq _ n).symm)
  let G:Census (m*n) (fun x y=>P x y ∧ Q x y) ≃ Census m P × Census n Q:={
    toFun:=fun z=>(⟨(F z.val).1,((ok _).mp z.2).1⟩,⟨(F z.val).2,((ok _).mp z.2).2⟩)
    invFun:=fun z=>⟨F.symm (z.1.val,z.2.val),(ok _).mpr (by simpa using And.intro z.1.2 z.2.2)⟩
    left_inv:=fun _=>Subtype.ext (by simp)
    right_inv:=fun _=>Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  exact (Nat.card_congr G).trans (Nat.card_prod ..)

#print axioms census_mul
end PowerfulEuclid.EqualityCase

