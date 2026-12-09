import PrimeNormEigenvalue
namespace PowerfulEuclid.TwistSymbols
open Finset ZMod

private theorem primitive_left {A B R:Type*} [CommRing A] [CommRing B] [CommRing R]
    (e:R≃+*A×B) {ψ:AddChar R ℂ} (prim:ψ.IsPrimitive):
    (ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl A B))).IsPrimitive:=by
  intro a nz trivial_
  have u:e.symm (a,0)≠0:=by intro Z;apply nz;simpa using congrArg (fun z:R=>(e z).1) Z
  apply prim u
  ext z
  have V:=DFunLike.congr_fun trivial_ (e z).1
  change ψ (e.symm (a*(e z).1,0))=1 at V
  change ψ (e.symm (a,0)*z)=1
  convert V using 2
  apply e.injective
  simp
  ext <;> simp

private theorem primitive_right {A B R:Type*} [CommRing A] [CommRing B] [CommRing R]
    (e:R≃+*A×B) {ψ:AddChar R ℂ} (prim:ψ.IsPrimitive):
    (ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr A B))).IsPrimitive:=by
  intro b nz trivial_
  have u:e.symm (0,b)≠0:=by intro Z;apply nz;simpa using congrArg (fun z:R=>(e z).2) Z
  apply prim u
  ext z
  have V:=DFunLike.congr_fun trivial_ (e z).2
  change ψ (e.symm (0,b*(e z).2))=1 at V
  change ψ (e.symm (0,b)*z)=1
  convert V using 2
  apply e.injective
  simp
  ext <;> simp

private def regroup {A B R:Type*} (e:R≃A×B):R×R≃(A×A)×(B×B) where
  toFun z:=(((e z.1).1,(e z.2).1),((e z.1).2,(e z.2).2))
  invFun z:=(e.symm (z.1.1,z.2.1),e.symm (z.1.2,z.2.2))
  left_inv:=by intro p;simp
  right_inv:=by intro p;simp

theorem coprime_norm_eigenvalue {a b:ℕ} [NeZero a] [NeZero b] (cop:a.Coprime b)
    (ha:NormEigenvalue a) (hb:NormEigenvalue b):NormEigenvalue (a*b):=by
  intro ψ prim i j
  let e:=ZMod.chineseRemainder cop
  let ψa:=ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl (ZMod a) (ZMod b)))
  let ψb:=ψ.compAddMonoidHom (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr (ZMod a) (ZMod b)))
  have split (z:ZMod (a*b)):ψ z=ψa (e z).1*ψb (e z).2:=by
    change ψ z=ψ (e.symm ((e z).1,0))*ψ (e.symm (0,(e z).2))
    rw [←AddChar.map_add_eq_mul,←map_add]
    simp
  have chi (z:ZMod (a*b)):jacChar (a*b) z=jacChar a (e z).1*jacChar b (e z).2:=by
    have cast (m:ℕ):jacChar (a*b) (m:ZMod (a*b))=jacChar a m*jacChar b m:=by
      rw [jacChar_nat,jacChar_nat,jacChar_nat,jacobiSym.mul_right' _ (NeZero.ne a) (NeZero.ne b),Int.cast_mul]
    have V:=cast z.val
    have Z:e z=((z.val:ZMod a),(z.val:ZMod b)):=by
      calc
        _ = e (z.val:ZMod (a*b)):=by rw [ZMod.natCast_zmod_val]
        _ = _:=by rw [map_natCast];rfl
    rw [Z]
    simpa only [ZMod.natCast_zmod_val] using V
  let fa:=fun z:ZMod a×ZMod a=>jacChar a (z.1^2+z.2^2)*ψa ((e i).1*z.1+(e j).1*z.2)
  let fb:=fun z:ZMod b×ZMod b=>jacChar b (z.1^2+z.2^2)*ψb ((e i).2*z.1+(e j).2*z.2)
  let E:=regroup e.toEquiv
  have norm (x y:ZMod (a*b)):e (x^2+y^2)=((e x).1^2+(e y).1^2,(e x).2^2+(e y).2^2):=by
    apply Prod.ext <;> simp [pow_two]
  have phase (x y:ZMod (a*b)):e (i*x+j*y)=((e i).1*(e x).1+(e j).1*(e y).1,(e i).2*(e x).2+(e j).2*(e y).2):=by
    apply Prod.ext <;> simp
  have point (z:ZMod (a*b)×ZMod (a*b)):
      jacChar (a*b) (z.1^2+z.2^2)*ψ (i*z.1+j*z.2)=fa (E z).1*fb (E z).2:=by
    rw [chi,split,norm,phase]
    exact mul_mul_mul_comm _ _ _ _
  simp_rw [point]
  rw [Equiv.sum_comp E (fun z=>fa z.1*fb z.2),Fintype.sum_prod_type,←sum_mul_sum]
  rw [ha ψa (primitive_left e prim),hb ψb (primitive_right e prim),chi]
  rw [norm,Nat.cast_mul]
  change (a:ℂ)*_*((b:ℂ)*_)=((a:ℂ)*b)*(_*_)
  ring
#print axioms coprime_norm_eigenvalue
end PowerfulEuclid.TwistSymbols
