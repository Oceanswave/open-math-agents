import ProjectiveNormFourier
namespace PowerfulEuclid.TwistSymbols
open Finset
def NormEigenvalue (b:ℕ) [NeZero b]:Prop:=∀ψ:AddChar (ZMod b) ℂ,ψ.IsPrimitive →
  ∀i j:ZMod b,(∑z:ZMod b×ZMod b,jacChar b (z.1^2+z.2^2)*ψ (i*z.1+j*z.2))=(b:ℂ)*jacChar b (i^2+j^2)

theorem prime_norm_eigenvalue {p:ℕ} [Fact p.Prime] (odd:p≠2):NormEigenvalue p:=by
  intro ψ prim i j
  have two:(2:ZMod p)≠0:=by
    change ((2:ℕ):ZMod p)≠0
    rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two]
    exact odd
  have eq (z:ZMod p):jacChar p z=(quadraticChar (ZMod p) z:ℂ):=by
    change (jacobiSym (z.val:ℤ) p:ℂ)=_
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simp
  simp_rw [eq]
  simpa only [ZMod.card] using finite_field_norm_fourier ((ZMod.ringChar_zmod_n p).substr odd) two ψ
    (fun a=>by simpa only [mul_comm a,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift a prim) i j

theorem norm_eigenvalue_one:NormEigenvalue 1:=by
  intro ψ _ i j
  simp [jacChar,jacobiSym.one_right,Subsingleton.elim i 0,Subsingleton.elim j 0]
#print axioms prime_norm_eigenvalue
#print axioms norm_eigenvalue_one
end PowerfulEuclid.TwistSymbols
