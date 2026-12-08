import CoprimePatternProduct
namespace PowerfulEuclid.EqualityCase

abbrev primitiveDivBox (H M:ℕ):=Census H (fun a b=>(a+1).Coprime (b+1) ∧ M∣(a+1)^4+(b+1)^4)

theorem primitive_direction {x y M:ℕ} (cop:x.Coprime y) (hit:M∣x^4+y^4):
    ∃r:Root M,(x:ZMod M)=r.val*(y:ZMod M):=by
  have yc:y.Coprime M:=(denominator_coprime_iff hit).mp (by rw [cop.gcd_eq_one];exact Nat.coprime_one_left M)
  let u:=ZMod.unitOfCoprime y yc
  have uy:(u:ZMod M)=y:=rfl
  have z:((x^4+y^4:ℕ):ZMod M)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
  have hit':(x:ZMod M)^4+(u:ZMod M)^4=0:=by push_cast at z;rwa [uy]
  let v:UnitPair M:=⟨(x,u),hit'⟩
  let w:=(quarticDirections M).symm v
  have eq:quarticDirections M w=v:=Equiv.apply_symm_apply _ _
  have a:=congrArg (fun s:UnitPair M=>s.val.1) eq
  have b:=congrArg (fun s:UnitPair M=>s.val.2) eq
  change w.1.val*(w.2:ZMod M)=(x:ZMod M) at a
  change w.2=u at b
  exact ⟨w.1,by rw [b,uy] at a;exact a.symm⟩

noncomputable def boxDirection {H M:ℕ} (w:primitiveDivBox H M):Root M:=
  Classical.choose (primitive_direction w.property.1 w.property.2)

theorem box_direction_spec {H M:ℕ} (w:primitiveDivBox H M):
    ((w.val.1.val+1:ℕ):ZMod M)=(boxDirection w).val*((w.val.2.val+1:ℕ):ZMod M):=
  Classical.choose_spec (primitive_direction w.property.1 w.property.2)

theorem same_direction_cross {H M:ℕ} {v w:primitiveDivBox H M} (eq:boxDirection v=boxDirection w):
    (v.val.1.val+1)*(w.val.2.val+1)≡(w.val.1.val+1)*(v.val.2.val+1) [MOD M]:=by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul,Nat.cast_mul,box_direction_spec v,box_direction_spec w,eq]
  ring

theorem primitive_cross_equal {x y u v:ℕ} (xp:0 < x) (xy:x.Coprime y) (uv:u.Coprime v)
    (cross:x*v=u*y):x=u ∧ y=v:=by
  have xu:x∣u:=xy.dvd_mul_right.mp (cross ▸ (dvd_mul_right x v))
  have ux:u∣x:=uv.dvd_mul_right.mp (cross.symm ▸ (dvd_mul_right u y))
  obtain rfl:=Nat.dvd_antisymm xu ux
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left xp cross).symm⟩

theorem primitive_box_large_modulus (H M:ℕ) (large:H^2 < M):
    Nat.card (primitiveDivBox H M) ≤ Nat.card (Root M):=by
  letI : NeZero M:=⟨(Nat.zero_le (H^2) |>.trans_lt large).ne'⟩
  apply Nat.card_le_card_of_injective boxDirection
  intro v w eq
  have bound (u u':Fin H):(u.val+1)*(u'.val+1)<M:=
    (by simpa [pow_two] using Nat.mul_le_mul u.isLt u'.isLt : (u.val+1)*(u'.val+1)≤H^2).trans_lt large
  have cross:=(same_direction_cross eq).eq_of_lt_of_lt (bound _ _) (bound _ _)
  obtain ⟨a,b⟩:=primitive_cross_equal (Nat.succ_pos _) v.property.1 w.property.1 cross
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem primitive_box_small_modulus (H M:ℕ) (mp:0 < M):
    Nat.card (primitiveDivBox H M) ≤ Nat.card (Root M)*H*(H/M+1):=by
  letI : NeZero M:=⟨mp.ne'⟩
  let tag:primitiveDivBox H M→(Root M × Fin H) × Fin (H/M+1):=fun w=>
    ((boxDirection w,w.val.2),⟨(w.val.1.val+1)/M,Nat.lt_succ_of_le (Nat.div_le_div_right w.val.1.isLt)⟩)
  have inj:Function.Injective tag:=by
    intro v w eq
    have r:=congrArg (fun u:((Root M × Fin H) × Fin (H/M+1))=>u.1.1) eq
    have y: v.val.2=w.val.2:=congrArg (fun u:((Root M × Fin H) × Fin (H/M+1))=>u.1.2) eq
    have k:(v.val.1.val+1)/M=(w.val.1.val+1)/M:=congrArg (fun u:((Root M × Fin H) × Fin (H/M+1))=>u.2.val) eq
    have hv:=box_direction_spec v
    rw [show boxDirection v=boxDirection w from r,y,←box_direction_spec w] at hv
    have rem:=(ZMod.natCast_eq_natCast_iff' _ _ _).mp hv
    have a:=Nat.mod_add_div (v.val.1.val+1) M
    have b:=Nat.mod_add_div (w.val.1.val+1) M
    rw [k,rem] at a
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) y)
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective tag inj

#print axioms primitive_box_large_modulus
#print axioms primitive_box_small_modulus
end PowerfulEuclid.EqualityCase

