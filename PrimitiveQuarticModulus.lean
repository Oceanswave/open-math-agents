import CoprimeResidueEquidistribution
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

theorem primitive_mod_gcd (M x y:ℕ):primitiveMod M x y ↔ (x.gcd y).Coprime M:=by
  constructor
  · intro test
    apply Nat.coprime_of_dvd
    intro p hp xy dv
    exact test p hp dv ⟨xy.trans (Nat.gcd_dvd_left _ _),xy.trans (Nat.gcd_dvd_right _ _)⟩
  · intro c p hp dv h
    exact hp.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_gcd h.1 h.2) dv)

theorem primitive_quartic_census (M:ℕ) (mp:0 < M):
    Nat.card (Census M (fun x y=>primitiveMod M x y ∧ M∣x^4+y^4))=Nat.card (Root M)*M.totient:=by
  letI : NeZero M:=⟨mp.ne'⟩
  let E:Census M (fun x y=>primitiveMod M x y ∧ M∣x^4+y^4) ≃ PrimitivePart M:={
    toFun:=fun z=>⟨⟨z.val,z.property.2⟩,(denominator_coprime_iff z.property.2).mp ((primitive_mod_gcd ..).mp z.property.1)⟩
    invFun:=fun z=>⟨z.val.val,(primitive_mod_gcd ..).mpr ((denominator_coprime_iff z.val.property).mpr z.property),z.val.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  rw [Nat.card_congr E,Nat.card_congr (primitivePairs M),unit_pair_count]

theorem primitive_mod_prime_pow {p:ℕ} (hp:p.Prime) (e x y:ℕ):
    primitiveMod (p^(e+1)) x y ↔ primitiveAt p x y:=by
  constructor
  · exact fun c=>c p hp (dvd_pow_self _ (by omega))
  · intro h q prime dv
    have eq:q=p:=(Nat.prime_dvd_prime_iff_eq prime hp).mp (prime.dvd_of_dvd_pow dv)
    exact eq ▸ h

def multipleCoordinates {p:ℕ} (hp:0 < p) (e:ℕ):
    {x:Fin (p^(e+1)) // p∣x.val} ≃ Fin (p^e) where
  toFun x:=⟨x.val.val/p,(Nat.div_lt_iff_lt_mul hp).mpr (by simpa only [←pow_succ] using x.val.isLt)⟩
  invFun x:=⟨⟨x.val*p,(by rw [pow_succ];exact Nat.mul_lt_mul_of_pos_right x.isLt hp)⟩,dvd_mul_left ..⟩
  left_inv x:=Subtype.ext (Fin.ext (Nat.div_mul_cancel x.property))
  right_inv x:=Fin.ext (Nat.mul_div_cancel _ hp)

theorem primitive_power_population {p:ℕ} (hp:p.Prime) (e:ℕ):
    Nat.card (Census (p^(e+1)) (primitiveMod (p^(e+1))))=(p^e)^2*(p^2-1):=by
  let M:=p^(e+1)
  let T:={x:Fin M // p∣x.val}
  let Q:=fun x y:ℕ=>p∣x ∧ p∣y
  let E:Census M Q ≃ T × T:={
    toFun:=fun z=>(⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
    invFun:=fun z=>⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
  have size:Nat.card (Census M Q)=(p^e)^2:=by
    rw [Nat.card_congr (E.trans ((multipleCoordinates hp.pos e).prodCongr (multipleCoordinates hp.pos e))),Nat.card_prod,Nat.card_fin,pow_two]
  have eq:primitiveMod M=(fun x y=>¬Q x y):=by funext x y;apply propext;exact primitive_mod_prime_pow hp e x y
  have parts:=census_complements M Q
  rw [size,←eq] at parts
  change Nat.card (Census M (primitiveMod M))=_
  have pw:M^2=(p^e)^2*p^2:=by dsimp[M];rw [pow_succ p e,mul_pow]
  have one:1≤p^2:=one_le_pow₀ hp.one_le
  rw [pw] at parts
  rw [Nat.mul_sub,Nat.mul_one];omega

theorem primitive_mod_divisibility {M:ℕ} (mp:0 < M):
    Tendsto (conditionalFraction (fun x y=>M∣x^4+y^4)) atTop
      (𝓝 (((Nat.card (Root M)*M.totient:ℕ):ℝ)/(Nat.card (Census M (primitiveMod M)):ℝ))):=by
  have stable:Stable M (fun x y=>M∣x^4+y^4):=fun h j=>((h.pow 4).add (j.pow 4)).dvd_iff (dvd_refl M)
  have lim:=coprime_residue_equidistribution mp stable
  unfold primitiveResidueRate at lim
  rwa [primitive_quartic_census M mp] at lim

#print axioms primitive_quartic_census
#print axioms primitive_power_population
#print axioms primitive_mod_divisibility
end PowerfulEuclid.EqualityCase

