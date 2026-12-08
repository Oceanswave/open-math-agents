import PrimitiveValuationLaws
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

theorem primitive_rate_product {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n)
    {P Q:ℕ→ℕ→Prop} (ps:Stable m P) (qs:Stable n Q):
    primitiveResidueRate (m*n) (fun x y=>P x y ∧ Q x y)=primitiveResidueRate m P*primitiveResidueRate n Q:=by
  let X:=fun x y=>primitiveMod m x y ∧ P x y
  let Y:=fun x y=>primitiveMod n x y ∧ Q x y
  have eq:(fun x y=>primitiveMod (m*n) x y ∧ (P x y ∧ Q x y))=(fun x y=>X x y ∧ Y x y):=by
    funext x y
    apply propext
    simp only [X,Y,primitive_mod_gcd,Nat.coprime_mul_iff_right]
    tauto
  have sx:Stable m X:=fun h j=>and_congr (primitive_mod_stable m h j) (ps h j)
  have sy:Stable n Y:=fun h j=>and_congr (primitive_mod_stable n h j) (qs h j)
  unfold primitiveResidueRate;rw [eq,census_mul mp np co sx sy,population_mul mp np co]
  change (_:ℝ)/_=((Nat.card (Census m X):ℝ)/_)*((Nat.card (Census n Y):ℝ)/_)
  push_cast;ring

theorem conditional_pattern_product {m n:ℕ} (mp:0 < m) (np:0 < n) (co:m.Coprime n)
    {P Q:ℕ→ℕ→Prop} (ps:Stable m P) (qs:Stable n Q):
    Tendsto (conditionalFraction (fun x y=>P x y ∧ Q x y)) atTop (𝓝 (primitiveResidueRate m P*primitiveResidueRate n Q)):=
  primitive_rate_product mp np co ps qs ▸ coprime_residue_equidistribution (mul_pos mp np) (stable_and ps qs)

theorem split_exact_rate {p:ℕ} (hp:p.Prime) (res:p%8=1) (e:ℕ):
    primitiveResidueRate (p^(e+2)) (depthIs p (e+1))=4*((p:ℝ)-1)/((p:ℝ)^(e+1)*(p+1)):=
  tendsto_nhds_unique (coprime_residue_equidistribution (pow_pos hp.pos _) (depth_stable p (e+1))) (coprime_split_valuation hp res e)

#print axioms primitive_rate_product
#print axioms conditional_pattern_product
#print axioms split_exact_rate
end PowerfulEuclid.EqualityCase

