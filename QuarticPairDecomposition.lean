import QuarticMinimumDirections
namespace PowerfulEuclid.EqualityCase
abbrev AllPair (m:ℕ):={v:ZMod m × ZMod m // v.1^4+v.2^4=0}
abbrev SmallPair (m:ℕ):={v:Fin m × Fin m // m∣v.1.val^4+v.2.val^4}
abbrev PrimitivePart (m:ℕ):={v:SmallPair m // v.val.2.val.Coprime m}
abbrev SingularPart (m:ℕ):={v:SmallPair m // ¬v.val.2.val.Coprime m}

theorem nat_pair_iff (m x y:ℕ):
    m∣x^4+y^4 ↔ (x:ZMod m)^4+(y:ZMod m)^4=0:=by
  rw [←ZMod.natCast_eq_zero_iff (x^4+y^4) m]
  push_cast
  rfl

def residuePairs (m:ℕ) [NeZero m]:SmallPair m ≃ AllPair m:=by
  let toAll:SmallPair m→AllPair m:=fun v=>⟨(v.val.1.val,v.val.2.val),(nat_pair_iff ..).mp v.2⟩
  let toSmall:AllPair m→SmallPair m:=fun v=>
    ⟨(⟨v.val.1.val,ZMod.val_lt _⟩,⟨v.val.2.val,ZMod.val_lt _⟩),
      (nat_pair_iff ..).mpr (by simpa only [ZMod.natCast_zmod_val] using v.2)⟩
  refine ⟨toAll,toSmall,?_,?_⟩
  · intro v;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact ZMod.val_natCast_of_lt v.val.1.isLt
    · exact ZMod.val_natCast_of_lt v.val.2.isLt
  · intro v;apply Subtype.ext;apply Prod.ext <;> exact ZMod.natCast_zmod_val _

def primitivePairs (m:ℕ) [NeZero m]:PrimitivePart m ≃ UnitPair m:=by
  let forward:PrimitivePart m→UnitPair m:=fun v=>
    ⟨(v.val.val.1.val,ZMod.unitOfCoprime v.val.val.2.val v.property), (nat_pair_iff ..).mp v.val.property⟩
  let back:UnitPair m→PrimitivePart m:=fun v=>
    ⟨⟨(⟨v.val.1.val,ZMod.val_lt _⟩,⟨(v.val.2:ZMod m).val,ZMod.val_lt _⟩),
      (nat_pair_iff ..).mpr (by simpa only [ZMod.natCast_zmod_val] using v.property)⟩,
      by
        apply (ZMod.isUnit_iff_coprime ((v.val.2:ZMod m).val) m).mp
        rw [ZMod.natCast_zmod_val]
        exact v.val.2.isUnit⟩
  refine ⟨forward,back,?_,?_⟩
  · intro v;apply Subtype.ext;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact ZMod.val_natCast_of_lt v.val.val.1.isLt
    · exact ZMod.val_natCast_of_lt v.val.val.2.isLt
  · intro v;apply Subtype.ext;apply Prod.ext
    · exact ZMod.natCast_zmod_val _
    · apply Units.ext;exact ZMod.natCast_zmod_val _

theorem all_pair_partition (m:ℕ) [NeZero m]:
    Nat.card (AllPair m)=Nat.card (UnitPair m)+Nat.card (SingularPart m):=by
  classical
  let E:=Equiv.sumCompl (fun v:SmallPair m=>v.val.2.val.Coprime m)
  calc Nat.card (AllPair m)=Nat.card (SmallPair m):=Nat.card_congr (residuePairs m).symm
       _=Nat.card (PrimitivePart m ⊕ SingularPart m):=Nat.card_congr E.symm
       _=Nat.card (UnitPair m)+Nat.card (SingularPart m):=by rw [Nat.card_sum,Nat.card_congr (primitivePairs m)]

def allPairsCRT {m n:ℕ} (co:m.Coprime n):AllPair (m*n) ≃ AllPair m × AllPair n:=by
  let E:=ZMod.chineseRemainder co
  let F:ZMod (m*n) × ZMod (m*n) ≃ (ZMod m × ZMod m) × (ZMod n × ZMod n):=
    (E.toEquiv.prodCongr E.toEquiv).trans (Equiv.prodProdProdComm ..)
  have both (p:ZMod (m*n) × ZMod (m*n)):p.1^4+p.2^4=0 ↔
      (F p).1.1^4+(F p).1.2^4=0 ∧ (F p).2.1^4+(F p).2.2^4=0:=by
    rw [←E.injective.eq_iff,map_zero,map_add,map_pow,map_pow,Prod.ext_iff]
    rfl
  exact {
    toFun:=fun p=> (⟨(F p.val).1,((both _).mp p.2).1⟩,⟨(F p.val).2,((both _).mp p.2).2⟩)
    invFun:=fun p=>⟨F.symm (p.1.val,p.2.val),(both _).mpr (by simpa using And.intro p.1.2 p.2.2)⟩
    left_inv:=fun p=>Subtype.ext (by simp)
    right_inv:=fun p=>Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }

theorem all_pair_mul {m n:ℕ} (co:m.Coprime n):Nat.card (AllPair (m*n))=Nat.card (AllPair m)*Nat.card (AllPair n):=
  (Nat.card_congr (allPairsCRT co)).trans (Nat.card_prod _ _)
#print axioms all_pair_partition
#print axioms all_pair_mul
end PowerfulEuclid.EqualityCase

