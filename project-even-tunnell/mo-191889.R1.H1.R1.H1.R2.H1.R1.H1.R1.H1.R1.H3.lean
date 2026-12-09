import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Pass from the normalized plus symbols to a nonzero twisted Abel limit using the primitive Jacobi character and a finite Fourier identity. Credit: @Oceanswave. -/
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
end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology
noncomputable def twistGauss (b:ℕ) [NeZero b]:ℂ:=gaussSum (jacChar b) stdAddChar

theorem twist_mode {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b) (k:ℕ):
    ∑a:ZMod b,jacChar b a*stdAddChar ((k:ZMod b)*a)=twistGauss b*(jacobiSym (k:ℤ) b:ℂ):=by
  have e:=gaussSum_mulShift_of_isPrimitive stdAddChar (jacChar_primitive odd sq) (k:ZMod b)
  rw [jacChar_inverse,jacChar_nat,mul_comm] at e
  exact e

theorem twistGauss_ne_zero {b:ℕ} [NeZero b] (odd:b%2=1) (sq:Squarefree b):twistGauss b≠0:=by
  intro zero_
  have eq:ZMod.dft (fun a:ZMod b=>jacChar b a)=0:=by
    funext k
    have v:=(jacChar_primitive odd sq).fourierTransform_eq_inv_mul_gaussSum k
    rw [show gaussSum (jacChar b) stdAddChar=0 from zero_,mul_zero] at v
    exact v
  have h: (fun a:ZMod b=>jacChar b a)=0:=ZMod.dft.injective (eq.trans (map_zero _).symm)
  have one_:=congrFun h 1
  simpa using one_

end PowerfulEuclid.TwistSymbols
namespace PowerfulEuclid.TwistSymbols
open ZMod DirichletCharacter Finset Filter Topology

theorem jacChar_int (a:ℤ) (b:ℕ) [NeZero b]:jacChar b a=(jacobiSym a b:ℂ):=by
  change (↑(jacobiSym (↑((a:ZMod b).val):ℤ) b):ℂ)=_
  congr 1
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  simp

theorem jacChar_reflect {b:ℕ} [NeZero b] (one:b%4=1) (a:ZMod b):jacChar b (-a)=jacChar b a:=by
  have e:jacChar b (-1)=1:=by
    rw [show (-1:ZMod b)=((-1:ℤ):ZMod b) by norm_num,jacChar_int,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one one)),
      ZMod.χ₄_nat_one_mod_four one,Int.cast_one]
  rw [←neg_one_mul a,map_mul,e,one_mul]

noncomputable def packet {b:ℕ} [NeZero b] (c:ℕ→ℂ) (k:ℕ) (a:ZMod b):ℂ:=
  ∑n∈range k,c n*stdAddChar ((n:ZMod b)*a)
noncomputable def centralPacket (b:ℕ) (c:ℕ→ℂ) (k:ℕ):ℂ:=
  ∑n∈range k,(jacobiSym (n:ℤ) b:ℂ)*c n
noncomputable def plusPart {b:ℕ} [NeZero b] (P:ZMod b→ℂ) (a:ZMod b):ℂ:=(P a+P (-a))/2

theorem plus_weighted {b:ℕ} [NeZero b] (one:b%4=1) (P:ZMod b→ℂ):
    ∑a:ZMod b,jacChar b a*plusPart P a=∑a:ZMod b,jacChar b a*P a:=by
  have mirror: (∑a:ZMod b,jacChar b a*P (-a))=∑a:ZMod b,jacChar b a*P a:=by
    simpa only [Equiv.neg_apply,jacChar_reflect one] using Equiv.sum_comp (Equiv.neg (ZMod b)) (fun a=>jacChar b a*P a)
  simp only [plusPart,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib,mirror]
  ring

theorem packet_value {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b) (c:ℕ→ℂ) (k:ℕ):
    ∑a:ZMod b,jacChar b a*plusPart (packet c k) a=twistGauss b*centralPacket b c k:=by
  rw [plus_weighted one]
  simp only [packet,centralPacket,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [←mul_assoc,←twist_mode (by omega) sq,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem list_weight {b:ℕ} [NeZero b] (v:ℕ→ℤ):
    (((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ):ℂ)=
    ∑a:ZMod b,jacChar b a*(v a.val:ℂ):=by
  let fn (a:ℕ):ℤ:=jacobiSym (a:ℤ) b*v a
  have fold (k:ℕ):(List.range k).foldl (fun z a=>z+fn a) 0=∑a∈range k,fn a:=by
    induction k with
    | zero=>simp
    | succ n ih=>simp [List.range_succ,Finset.sum_range_succ,ih]
  have conv (f:ℕ→ℂ):(∑a:ZMod b,f a.val)=∑a∈range b,f a:=by
    cases b with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>exact Fin.sum_univ_eq_sum_range f (n+1)
  rw [fold,Int.cast_sum,←conv]
  apply Finset.sum_congr rfl
  intro a _
  change (↑(jacobiSym _ b*v a.val):ℂ)=_
  rw [Int.cast_mul];rfl

theorem packet_limit {b:ℕ} [NeZero b] (one:b%4=1) (sq:Squarefree b)
    {α:Type*} (l:Filter α) (coeff:α→ℕ→ℂ) (length:α→ℕ) (v:ℕ→ℤ) (scale:ℂ)
    (h:∀a:ZMod b,Tendsto (fun r=>plusPart (packet (coeff r) (length r)) a) l (𝓝 (scale*(v a.val:ℂ)))):
    Tendsto (fun r=>centralPacket b (coeff r) (length r)) l
      (𝓝 (scale*((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ)/twistGauss b)):=by
  have nz:=twistGauss_ne_zero (b:=b) (by omega) sq
  have lim:=tendsto_finsetSum Finset.univ (fun a _=>(h a).const_mul (jacChar b a))
  have orig (r:α):(∑a:ZMod b,jacChar b a*plusPart (packet (coeff r) (length r)) a)/twistGauss b=centralPacket b (coeff r) (length r):=by
    rw [packet_value one sq];field_simp
  have dest:(∑a:ZMod b,jacChar b a*(scale*v a.val))=scale*((List.range b).foldl (fun (z:ℤ) (a:ℕ)=>z+jacobiSym a b*v a) 0:ℤ):=by
    rw [list_weight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _;ring
  rw [←dest]
  exact (lim.div_const (twistGauss b)).congr orig
end PowerfulEuclid.TwistSymbols
open PowerfulEuclid.TwistSymbols
theorem OMA.solution:OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H3:=by
  intro b pos
  dsimp only
  letI : NeZero b:=⟨pos.ne'⟩
  intro sq res c len v s nz limits value
  refine ⟨_,div_ne_zero (mul_ne_zero nz (Int.cast_ne_zero.mpr value)) (twistGauss_ne_zero (b:=b) (by omega) sq),?_⟩
  exact packet_limit (b:=b) (by omega) sq Filter.atTop c len v s limits
