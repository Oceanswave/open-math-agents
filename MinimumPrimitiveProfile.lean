import CoprimePatternProduct
open private PowerfulEuclid.EqualityCase.prime73993169 PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase
open Filter
open scoped Topology

theorem minimum_primitive_profile_rate:primitiveResidueRate profileModulus profile=
    1069724831946735616/58070844716315516932247547461185511797373184983342595:=by
  have c1:Nat.Coprime (17^(3+1)) (73993169^(2+1)):=by decide +kernel
  have c2:Nat.Coprime (17^(3+1)*73993169^(2+1)) (338837713^(2+1)):=by decide +kernel
  unfold profileModulus profile
  rw [primitive_rate_product (by decide) (by decide) c2 (stable_and (depth_stable 17 3) (depth_stable 73993169 2)) (depth_stable 338837713 2),
    primitive_rate_product (by decide) (by decide) c1 (depth_stable 17 3) (depth_stable 73993169 2),
    split_exact_rate (by decide : Nat.Prime 17) (by decide) 2,split_exact_rate PowerfulEuclid.EqualityCase.prime73993169 (by decide) 1,
    split_exact_rate PowerfulEuclid.EqualityCase.prime338837713 (by decide) 1]
  norm_num

theorem minimum_primitive_profile_limit:Tendsto (conditionalFraction profile) atTop
    (𝓝 (1069724831946735616/58070844716315516932247547461185511797373184983342595)):=
  minimum_primitive_profile_rate ▸ coprime_residue_equidistribution (M:=profileModulus) (by decide)
    (stable_and (stable_and (depth_stable 17 3) (depth_stable 73993169 2)) (depth_stable 338837713 2))

#print axioms minimum_primitive_profile_rate
#print axioms minimum_primitive_profile_limit
end PowerfulEuclid.EqualityCase

