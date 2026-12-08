import QuarticPairDecomposition
namespace PowerfulEuclid.EqualityCase
abbrev ResidueBox (h q:ℕ):={v:Fin h × Fin h // q∣v.1.val^4+v.2.val^4}

theorem singular_bases {p e:ℕ} (prime:p.Prime) (z:SingularPart (p^(e+1))):
    p∣z.val.val.1.val ∧ p∣z.val.val.2.val:=by
  let x:=z.val.val.1.val
  let y:=z.val.val.2.val
  have py:p∣y:=by
    by_contra no
    have cop:y.Coprime p:=(prime.coprime_iff_not_dvd.mpr no).symm
    exact z.2 (cop.pow_right _)
  have pm:p∣p^(e+1):=dvd_pow_self _ (by omega)
  have pd:p∣x^4+y^4:=pm.trans z.val.2
  have py4:p∣y^4:=py.trans (dvd_pow_self _ (by decide))
  exact ⟨prime.dvd_of_dvd_pow ((Nat.dvd_add_iff_left py4).mpr pd),py⟩

def singularDescent {p e q:ℕ} (prime:p.Prime)
    (cancel:∀ t:ℕ,p^(e+1)∣p^4*t ↔ q∣t):
    SingularPart (p^(e+1)) ≃ ResidueBox (p^e) q:=by
  have small (x:Fin (p^(e+1))):x.val/p<p^e:=by
    apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
    simpa [pow_succ] using x.isLt
  have big (x:Fin (p^e)):x.val*p<p^(e+1):=by
    rw [pow_succ];exact Nat.mul_lt_mul_of_pos_right x.isLt prime.pos
  let down:SingularPart (p^(e+1))→ResidueBox (p^e) q:=fun z=>
    ⟨(⟨z.val.val.1.val/p,small _⟩,⟨z.val.val.2.val/p,small _⟩),by
      obtain ⟨hx,hy⟩:=singular_bases prime z
      apply (cancel _).mp
      change p^(e+1)∣p^4*((z.val.val.1.val/p)^4+(z.val.val.2.val/p)^4)
      rw [mul_add,←mul_pow,←mul_pow,Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hy]
      exact z.val.2⟩
  let up:ResidueBox (p^e) q→SingularPart (p^(e+1)):=fun z=>
    ⟨⟨(⟨z.val.1.val*p,big _⟩,⟨z.val.2.val*p,big _⟩),by
      change p^(e+1)∣(z.val.1.val*p)^4+(z.val.2.val*p)^4
      rw [mul_pow,mul_pow,←add_mul,mul_comm]
      exact (cancel _).mpr z.2⟩,by
      intro cop
      have py:p∣z.val.2.val*p:=dvd_mul_left _ _
      have pm:p∣p^(e+1):=dvd_pow_self _ (by omega)
      exact prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd py pm)⟩
  refine ⟨down,up,?_,?_⟩
  · intro z;apply Subtype.ext;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact Nat.div_mul_cancel (singular_bases prime z).1
    · exact Nat.div_mul_cancel (singular_bases prime z).2
  · intro z;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext <;> exact Nat.mul_div_cancel _ prime.pos

def residueBoxLift {q k:ℕ} (qp:0<q):
    ResidueBox (k*q) q ≃ SmallPair q × (Fin k × Fin k):=by
  let rem (x:Fin (k*q)):Fin q:=⟨x.val%q,Nat.mod_lt _ qp⟩
  let quo (x:Fin (k*q)):Fin k:=⟨x.val/q,(Nat.div_lt_iff_lt_mul qp).mpr x.isLt⟩
  let join (a:Fin q) (b:Fin k):Fin (k*q):=⟨b.val*q+a.val,
    calc b.val*q+a.val < b.val*q+q:=Nat.add_lt_add_left a.isLt _
         _=(b.val+1)*q:=by ring
         _ ≤ k*q:=Nat.mul_le_mul_right _ b.isLt⟩
  have reduce (x y:ℕ):q∣(x%q)^4+(y%q)^4 ↔ q∣x^4+y^4:=by
    have eq:=((Nat.mod_modEq x q).pow 4).add ((Nat.mod_modEq y q).pow 4)
    exact eq.dvd_iff (dvd_refl _)
  let down:ResidueBox (k*q) q→SmallPair q × (Fin k × Fin k):=fun v=>
    (⟨(rem v.val.1,rem v.val.2),(reduce ..).mpr v.2⟩,(quo v.val.1,quo v.val.2))
  have rj (a:Fin q) (b:Fin k):rem (join a b)=a:=by
    apply Fin.ext;change (b.val*q+a.val)%q=a.val;rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt a.isLt]
  have qj (a:Fin q) (b:Fin k):quo (join a b)=b:=by
    apply Fin.ext;change (b.val*q+a.val)/q=b.val;rw [Nat.mul_comm b.val q,Nat.mul_add_div qp,Nat.div_eq_of_lt a.isLt,Nat.add_zero]
  let up:SmallPair q × (Fin k × Fin k)→ResidueBox (k*q) q:=fun v=>
    ⟨(join v.1.val.1 v.2.1,join v.1.val.2 v.2.2),by
      apply (reduce ..).mp
      change q∣(rem (join _ _)).val^4+(rem (join _ _)).val^4
      rw [rj,rj];exact v.1.2⟩
  have jr (x:Fin (k*q)):join (rem x) (quo x)=x:=by
    apply Fin.ext;change x.val/q*q+x.val%q=x.val;rw [mul_comm,Nat.div_add_mod]
  refine ⟨down,up,?_,?_⟩
  · intro v;apply Subtype.ext;apply Prod.ext <;> exact jr _
  · intro v;apply Prod.ext
    · apply Subtype.ext;apply Prod.ext <;> exact rj _ _
    · apply Prod.ext <;> exact qj _ _

#print axioms singularDescent
#print axioms residueBoxLift
end PowerfulEuclid.EqualityCase

