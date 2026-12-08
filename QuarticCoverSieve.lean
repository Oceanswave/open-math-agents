import RecoverQuarticCovers
import PrimeHeightSearch
namespace PowerfulEuclid.CongruentFilter.CoverSieve

inductive Kind | middle | plus | minus deriving DecidableEq, Repr

def poly {R:Type*} [CommRing R] (k:Kind) (a b:R):R:=match k with
  | .middle=>a^4+b^4
  | .plus=>a^4+4*b^4+12*a^2*b^2
  | .minus=>a^4+4*b^4-12*a^2*b^2

theorem homogenize {R:Type*} [CommRing R] (k:Kind) (a b:R):poly k (a*b) b=poly k a 1*b^4:=by
  cases k <;> simp only [poly] <;> ring

theorem cast_poly (p:ℕ) (k:Kind) (r s:ℕ):
    ((poly k (r:ℤ) (s:ℤ):ℤ):ZMod p)=poly k (r:ZMod p) s:=by
  cases k <;> simp [poly]

def isRoot (k:Kind) (p a:ℕ):Bool:=decide (poly k (a:ℤ) 1 % (p:ℤ)=0)
def possible (k:Kind) (p r s:ℕ):Bool:=
  let n:=(poly k (r:ℤ) s).toNat
  decide (0<n) && maybeSquare (n/p)

theorem possible_of_eq {k:Kind} {p r s z:ℕ} (pp:0<p) (zp:0<z)
    (eq:poly k (r:ℤ) s=(p:ℤ)*z^2):possible k p r s=true:=by
  have pn:poly k (r:ℤ) s=(p*z^2:ℕ):=by exact_mod_cast eq
  simp only [possible,pn,Int.toNat_natCast,Nat.mul_div_cancel_left _ pp,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Nat.mul_pos pp (pow_pos zp _),square_test.mpr ⟨z,by rw [pow_two]⟩⟩

theorem slope_of_eq {k:Kind} {p r s z:ℕ} (pr:p.Prime) (sp:0<s) (sm:s<p) (rm:r<p)
    (eq:poly k (r:ℤ) s=(p:ℤ)*z^2):
    ∃a<p,isRoot k p a=true ∧ r=a*s%p:=by
  letI:Fact p.Prime:=⟨pr⟩
  let S:ZMod p:=s
  have sn:S≠0:=by
    intro h
    have dv:p∣s:=(ZMod.natCast_eq_zero_iff s p).mp h
    exact (not_le_of_gt sm) (Nat.le_of_dvd sp dv)
  let A:ZMod p:=(r:ZMod p)/S
  have express:A*S=(r:ZMod p):=div_mul_cancel₀ _ sn
  have zero:poly k (r:ZMod p) (s:ZMod p)=0:=by
    rw [←cast_poly,eq];simp
  have root:poly k A 1=0:=by
    have h:=homogenize k A S
    rw [express] at h
    exact (mul_eq_zero.mp (h.symm.trans zero)).resolve_right (pow_ne_zero _ sn)
  have root':((poly k (A.val:ℤ) 1:ℤ):ZMod p)=0:=by
    change ((poly k (A.val:ℤ) ((1:ℕ):ℤ):ℤ):ZMod p)=0
    rw [cast_poly,Nat.cast_one,ZMod.natCast_zmod_val,root]
  have d: (p:ℤ)∣poly k (A.val:ℤ) 1:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp root'
  have v:A.val*s%p=r:=by
    have X:((A.val*s:ℕ):ZMod p)=(r:ZMod p):=by rw [Nat.cast_mul,ZMod.natCast_zmod_val];exact express
    exact ((ZMod.natCast_eq_natCast_iff' ..).mp X).trans (Nat.mod_eq_of_lt rm)
  exact ⟨A.val,ZMod.val_lt A,decide_eq_true (Int.emod_eq_zero_of_dvd d),v.symm⟩

def validates (k:Kind) (p:ℕ) (roots:List ℕ):Bool:=
  (List.range p).all (fun a=> !isRoot k p a || roots.contains a) &&
  roots.all (fun a=>(List.range p).all fun s=> !possible k p (a*s%p) s)

theorem ruled_out {p:ℕ} {k:Kind} {roots:List ℕ} (pr:p.Prime) (ok:validates k p roots=true)
    {r s z:ℕ} (sp:0<s) (zp:0<z) (rm:r<p) (sm:s<p):
    poly k (r:ℤ) s≠(p:ℤ)*z^2:=by
  intro eq
  obtain ⟨a,ap,root,coord⟩:=slope_of_eq pr sp sm rm eq
  obtain ⟨all_,no⟩:=Bool.and_eq_true_iff.mp ok
  have inc:=List.all_eq_true.mp all_ a (List.mem_range.mpr ap)
  simp only [root,Bool.not_true,Bool.false_or,List.contains_iff_mem] at inc
  have test:=List.all_eq_true.mp (List.all_eq_true.mp no a inc) s (List.mem_range.mpr sm)
  rw [←coord,possible_of_eq pr.pos zp eq] at test
  contradiction

#print axioms slope_of_eq
#print axioms ruled_out
end PowerfulEuclid.CongruentFilter.CoverSieve

