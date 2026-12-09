import StrictCurveCoefficientBounds
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
namespace PowerfulEuclid.CoefficientGrowth
open Finset Complex
noncomputable def legendreC (F:Type*) [Field F] [Fintype F] [DecidableEq F]:MulChar F ℂ:=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

theorem legendreC_value {F:Type*} [Field F] [Fintype F] [DecidableEq F] (v:F):
    legendreC F v=(quadraticChar F v:ℂ):=rfl

theorem quartic_sqrt (p:ℕ) [Fact p.Prime] (split:p%4=1):
    ∃χ:MulChar (ZMod p) ℂ,orderOf χ=4 ∧ χ^2=legendreC (ZMod p):=by
  let F:=ZMod p
  have d:4∣Fintype.card F-1:=by change 4∣Fintype.card (ZMod p)-1;rw [ZMod.card];omega
  obtain ⟨χ,O⟩:=MulChar.exists_mulChar_orderOf F d Complex.isPrimitiveRoot_I
  have ch:ringChar F≠2:=by change ringChar (ZMod p)≠2;rw [ZMod.ringChar_zmod_n];omega
  have non:legendreC F≠1:=by
    obtain ⟨v,minus⟩:=quadraticChar_exists_neg_one' ch
    intro e
    have h:=congrArg (fun a:MulChar F ℂ=>a v) e
    change (quadraticChar F v:ℂ)=(1:MulChar F ℂ) v at h
    norm_num [minus] at h
  have chiNon:χ^2≠1:=by
    intro e
    have d:=orderOf_dvd_of_pow_eq_one e
    rw [O] at d
    norm_num at d
  let E:=MulChar.equiv_rootsOfUnity F ℂ
  let V:=fun t:MulChar F ℂ=>((E t).val.val:ℂ)
  have inject:Function.Injective V:=Units.val_injective.comp (Subtype.val_injective.comp E.injective)
  have neg (t:MulChar F ℂ) (sq:t^2=1) (ne:t≠1):V t= -1:=by
    have h:=congrArg V sq
    have one:V 1=1:=by simp [V]
    have S:(V t)^2=1:=by simpa [V] using h
    exact (sq_eq_one_iff.mp S).resolve_left (fun v=>ne (inject (v.trans one.symm)))
  have pow4:χ^4=1:=O ▸ pow_orderOf_eq_one χ
  have charSq:(legendreC F)^2=1:=((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).sq_eq_one
  refine ⟨χ,O,inject ((neg _ ?_ chiNon).trans (neg _ charSq non).symm)⟩
  rwa [←pow_mul]

theorem jacobi_absolute {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (h:ringChar ℂ ≠ringChar F) (χ ψ:MulChar F ℂ) (X:χ≠1) (Y:ψ≠1) (XY:χ*ψ≠1):
    ‖jacobiSum χ ψ‖=Real.sqrt (Fintype.card F):=by
  have C:star (jacobiSum χ ψ)=jacobiSum χ⁻¹ ψ⁻¹:=by
    simp only [jacobiSum,star_sum,star_mul,MulChar.star_apply',mul_comm]
  have H:=jacobiSum_mul_jacobiSum_inv h X Y XY
  rw [←C] at H
  have N:=congrArg norm H
  rw [norm_mul,norm_star,Complex.norm_natCast] at N
  have sq:=Real.sq_sqrt (Nat.cast_nonneg (Fintype.card F) : (0:ℝ)≤_)
  nlinarith only [N,sq,Real.sqrt_nonneg (Fintype.card F),norm_nonneg (jacobiSum χ ψ)]
#print axioms quartic_sqrt
#print axioms jacobi_absolute
end PowerfulEuclid.CoefficientGrowth
