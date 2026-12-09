import OddGoodCurveModels
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve Finset

def affineTraceCount (p:ℕ) [NeZero p]:ℕ:=
  ((univ:Finset (ZMod p×ZMod p)).filter (fun z=>z.2^2=z.1^3-4*z.1)).card+1

theorem base_affine_count (p:ℕ) [Fact p.Prime] (odd:p≠2):
    Nat.card (baseCurve (ZMod p)).toAffine.Point=affineTraceCount p:=by
  let W:=baseCurve (ZMod p)
  have pos:2%p≠0:=by
    have ge:=Fact.out (p:=p.Prime) |>.two_le
    rw [Nat.mod_eq_of_lt (by omega : 2<p)]
    decide
  have nz:(2:ZMod p)≠0:=by
    intro zero
    have e:=congrArg ZMod.val zero
    simpa [ZMod.val_ofNat,pos] using e
  letI hW:W.IsElliptic:=W.isElliptic_iff.mpr (by rw [base_delta];exact (isUnit_iff_ne_zero.mpr nz).pow _)
  have same:{z:ZMod p×ZMod p|W.toAffine.Equation z.1 z.2}={z|z.2^2=z.1^3-4*z.1}:=by
    ext z
    change W.toAffine.Equation z.1 z.2 ↔ _
    rw [Affine.equation_iff]
    simp [W,baseCurve,sub_eq_add_neg]
  have E:=Nat.card_congr (Affine.pointEquiv W.toAffine)
  change Nat.card W.toAffine.Point=_
  rw [E]
  change Nat.card (Option {z:ZMod p×ZMod p // W.toAffine.Equation z.1 z.2})=_
  change Nat.card (Option ↥{z:ZMod p×ZMod p | W.toAffine.Equation z.1 z.2})=_
  rw [same]
  simp only [Nat.card_eq_fintype_card,Fintype.card_option,affineTraceCount]
  rw [Fintype.card_subtype]
  rfl

theorem trace_three:3+1-(Nat.card (baseCurve (ZMod 3)).toAffine.Point:ℤ)=0:=by
  rw [base_affine_count 3 (by decide)]
  decide +kernel

theorem trace_five:5+1-(Nat.card (baseCurve (ZMod 5)).toAffine.Point:ℤ)=2:=by
  letI : Fact (Nat.Prime 5):=⟨by decide⟩
  rw [base_affine_count 5 (by decide)]
  decide +kernel
#print axioms base_affine_count
#print axioms trace_three
#print axioms trace_five
end PowerfulEuclid.CoefficientGrowth

