import QuarticChineseCounts
namespace PowerfulEuclid.EqualityCase

theorem denominator_coprime_iff {m x y:ℕ} (hit:m∣x^4+y^4):
    (x.gcd y).Coprime m ↔ y.Coprime m:=by
  constructor
  · intro cop
    apply Nat.coprime_of_dvd
    intro p prime py pm
    have py4:p∣y^4:=dvd_trans py (dvd_pow_self y (by decide : 4≠0))
    have px4:p∣x^4:=(Nat.dvd_add_iff_left py4).mpr (pm.trans hit)
    have px:p∣x:=prime.dvd_of_dvd_pow px4
    exact (prime.not_dvd_one ((cop.gcd_eq_one) ▸ Nat.dvd_gcd (Nat.dvd_gcd px py) pm))
  · exact fun c=>c.coprime_dvd_left (Nat.gcd_dvd_right _ _)

abbrev UnitPair (m:ℕ):={v:ZMod m × (ZMod m)ˣ // v.1^4+(v.2:ZMod m)^4=0}

def quarticDirections (m:ℕ):Root m × (ZMod m)ˣ ≃ UnitPair m:=by
  let forward:Root m × (ZMod m)ˣ→UnitPair m:=fun v=>
    ⟨(v.1.val*(v.2:ZMod m),v.2),by dsimp only;rw [mul_pow,v.1.property];ring⟩
  let back:UnitPair m→Root m × (ZMod m)ˣ:=fun z=>
    (⟨z.val.1*((z.val.2⁻¹:(ZMod m)ˣ):ZMod m),by
      have eq:z.val.1^4= -(z.val.2:ZMod m)^4:=eq_neg_of_add_eq_zero_left z.2
      rw [mul_pow,eq,neg_mul,←mul_pow,Units.mul_inv];simp⟩,z.val.2)
  exact {
    toFun:=forward
    invFun:=back
    left_inv:=by rintro ⟨r,b⟩;apply Prod.ext
                 · apply Subtype.ext;change r.val*(b:ZMod m)*((b⁻¹:(ZMod m)ˣ):ZMod m)=r.val
                   rw [mul_assoc,Units.mul_inv,mul_one]
                 · rfl
    right_inv:=by rintro ⟨⟨x,b⟩,w⟩;apply Subtype.ext;apply Prod.ext
                  · change x*((b⁻¹:(ZMod m)ˣ):ZMod m)*(b:ZMod m)=x
                    rw [mul_assoc,Units.inv_mul,mul_one]
                  · rfl }

theorem unit_pair_count (m:ℕ) [NeZero m]:Nat.card (UnitPair m)=Nat.card (Root m)*m.totient:=by
  rw [←Nat.card_congr (quarticDirections m),Nat.card_prod,Nat.card_eq_fintype_card (α:=(ZMod m)ˣ),ZMod.card_units_eq_totient]

theorem odd_unit_pair_count {m:ℕ} (odd:Odd m):Nat.card (UnitPair m)=
    (∏ p∈m.primeFactors,(if p%8=1 then 4 else 0))*m.totient:=by
  letI:NeZero m:=⟨by obtain ⟨k,h⟩:=odd;omega⟩
  rw [unit_pair_count,odd_root_count m odd]

#print axioms denominator_coprime_iff
#print axioms quarticDirections
#print axioms unit_pair_count
#print axioms odd_unit_pair_count
end PowerfulEuclid.EqualityCase

