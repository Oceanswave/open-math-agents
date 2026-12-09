import OddAffineTraces
namespace PowerfulEuclid.CoefficientGrowth
open WeierstrassCurve

variable {F:Type*} [Field F]

def equationCoordinates (C:VariableChange F):(F×F) ≃ (F×F) where
  toFun q:=((C.u:F)^2*q.1+C.r,(C.u:F)^3*q.2+C.s*(C.u:F)^2*q.1+C.t)
  invFun q:=((q.1-C.r)/(C.u:F)^2,(q.2-C.s*(q.1-C.r)-C.t)/(C.u:F)^3)
  left_inv q:=by ext <;> dsimp <;> field_simp <;> ring
  right_inv q:=by ext <;> dsimp <;> field_simp <;> ring

theorem equation_coordinates (W:WeierstrassCurve F) (C:VariableChange F) (q:F×F):
    (C • W).toAffine.Equation q.1 q.2 ↔ W.toAffine.Equation ((equationCoordinates C q).1)
      ((equationCoordinates C q).2):=by
  rw [Affine.equation_iff',Affine.equation_iff']
  change _ ↔ _ = 0
  simp only [equationCoordinates,Equiv.coe_fn_mk,
    variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,variableChange_a₆,Units.val_inv_eq_inv_val]
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem card_variable_change (W:WeierstrassCurve F) (C:VariableChange F)
    [W.IsElliptic] [(C • W).IsElliptic]:
    Nat.card (C • W).toAffine.Point=Nat.card W.toAffine.Point:=by
  apply Nat.card_congr
  refine (Affine.pointEquiv _).trans ((Equiv.optionCongr ?_).trans (Affine.pointEquiv _).symm)
  exact (equationCoordinates C).subtypeEquiv (equation_coordinates W C)

theorem card_map_ring_equiv {k:Type*} [Field k] (e:F ≃+* k) (W:WeierstrassCurve F)
    [W.IsElliptic] [(W.map e.toRingHom).IsElliptic]:
    Nat.card W.toAffine.Point=Nat.card (W.map e.toRingHom).toAffine.Point:=by
  apply Nat.card_congr
  refine (Affine.pointEquiv _).trans ((Equiv.optionCongr ?_).trans (Affine.pointEquiv _).symm)
  apply (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv
  intro q
  change W.toAffine.Equation q.1 q.2 ↔ (W.map e.toRingHom).toAffine.Equation (e q.1) (e q.2)
  rw [Affine.equation_iff,Affine.equation_iff,←e.injective.eq_iff]
  simp
#print axioms equation_coordinates
#print axioms card_variable_change
#print axioms card_map_ring_equiv
end PowerfulEuclid.CoefficientGrowth

