import FrickeHornerCertificate
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open PowerfulEuclid.HornerBounds PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem certificate:2*(1000000000:ℤ)*1000000000<horner (numer 41) 1000000000 980843902 981204549 0 (20*41)*(3000000*(1000000000-981204549)):=by decide +kernel
theorem positive_twist_41:0<(radialValue (jacChar 41)).re:=by
  apply certified_positive (k:=10) (S:=1000000000) (lo:=980843902) (hi:=981204549) (by decide) (show Nat.Prime 41 by norm_num).squarefree
  · decide
  · decide
  · norm_num
  · norm_num
  · exact certificate
#print axioms positive_twist_41
end PowerfulEuclid.CoefficientGrowth.GaussianShells
