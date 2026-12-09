import EvenTwistSymbols
namespace PowerfulEuclid.TwistSymbols
open DirichletCharacter
private theorem jac_reduced (a b:ℕ):jacobiSym (↑(a%b):ℤ) b=jacobiSym (a:ℤ) b:=by
  rw [Int.natCast_mod,←jacobiSym.mod_left]

noncomputable def jacChar (b:ℕ) [NeZero b]:DirichletCharacter ℂ b where
  toFun a:=(jacobiSym (a.val:ℤ) b:ℂ)
  map_one':=by rw [ZMod.val_one_eq_one_mod,jac_reduced];simp
  map_mul' x y:=by rw [ZMod.val_mul,jac_reduced,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]
  map_nonunit' x h:=by
    have nu:¬IsUnit (x.val:ZMod b):=by simpa only [ZMod.natCast_zmod_val] using h
    have g:=mt (ZMod.isUnit_iff_coprime x.val b).mpr nu
    rw [jacobiSym.eq_zero_iff_not_coprime.mpr (by exact g), Int.cast_zero]

theorem jacChar_nat (a b:ℕ) [NeZero b]:jacChar b a=(jacobiSym (a:ℤ) b:ℂ):=by
  change (jacobiSym (↑((a:ZMod b).val):ℤ) b:ℂ)=_
  rw [ZMod.val_natCast,jac_reduced]

theorem jacChar_inverse (b:ℕ) [NeZero b]:(jacChar b)⁻¹=jacChar b:=by
  ext x
  rw [MulChar.inv_apply_eq_inv']
  change ((jacobiSym _ b:ℤ):ℂ)⁻¹=((jacobiSym _ b:ℤ):ℂ)
  rcases jacobiSym.trichotomy (↑((x:ZMod b).val):ℤ) b with e|e|e <;> rw [e] <;> norm_num

private theorem jac_congr {a t m:ℕ} (eq:a≡t [MOD m]):jacobiSym (a:ℤ) m=jacobiSym (t:ℤ) m:=by
  rw [←jac_reduced a,←jac_reduced t,show a%m=t%m from eq]

private theorem conductor_witness {b d:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b)
    (dvd:d∣b) (lt:d<b):∃a:ℕ,a≡1 [MOD d] ∧ jacobiSym (a:ℤ) b= -1:=by
  obtain ⟨m,factor⟩:=dvd
  have mgt : 1 < m := by
    by_contra! small
    interval_cases m <;> simp_all
  obtain ⟨p,prime,pm⟩:=Nat.exists_prime_and_dvd (by omega : m≠1)
  obtain ⟨k,mk⟩:=pm
  let t:=d*k
  have form:b=p*t:=by rw [factor,mk];dsimp [t];ring
  have tp : 0 < t := by
    by_contra! z
    have eq : t = 0 := by omega
    simp [form,eq] at odd
  have p2:p≠2:=by rintro rfl;rw [form] at odd;omega
  let : Fact p.Prime:=⟨prime⟩
  have cp:p.Coprime t:=Nat.coprime_of_squarefree_mul (form ▸ sq)
  obtain ⟨z,nonsq⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by simpa only [ZMod.ringChar_zmod_n] using p2)
  have neg:jacobiSym (z.val:ℤ) p= -1:=ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using nonsq)
  obtain ⟨a,ap,at'⟩:=Nat.chineseRemainder cp z.val 1
  refine ⟨a,at'.of_dvd (dvd_mul_right d k),?_⟩
  rw [form,jacobiSym.mul_right' _ prime.ne_zero tp.ne',jac_congr ap,jac_congr at',neg,Nat.cast_one,jacobiSym.one_left]
  simp

theorem jacChar_primitive {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b):(jacChar b).IsPrimitive:=by
  let χ:=jacChar b
  let d:=χ.conductor
  have factor:χ.FactorsThrough d:=χ.factorsThrough_conductor
  have le:d≤b:=Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne b)) factor.dvd
  change d=b
  by_contra neq
  obtain ⟨a,cong,neg⟩:=conductor_witness odd sq factor.dvd (by omega)
  have unit:IsCoprime (a:ℤ) (b:ℤ):=Int.isCoprime_iff_gcd_eq_one.mpr (by
    by_contra bad
    have zero_:=jacobiSym.eq_zero_iff_not_coprime.mpr bad
    omega)
  have image:χ (a:ZMod b)= -1:=by rw [show χ=jacChar b from rfl,jacChar_nat,neg];norm_num
  have lower:(a:ZMod d)=1:=by simpa using (ZMod.natCast_eq_natCast_iff a 1 d).mpr cong
  obtain ⟨hd,ψ,e⟩:=factor
  rw [e,←Int.cast_natCast,DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hd unit,Int.cast_natCast,lower,map_one] at image
  norm_num at image
#print axioms jacChar_nat
#print axioms jacChar_inverse
#print axioms jacChar_primitive
end PowerfulEuclid.TwistSymbols
