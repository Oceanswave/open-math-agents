import IntegerSwapMargins
namespace MinkowskiSeparation.Swaps.Distortion
open MinkowskiSeparation.Jump MinkowskiSeparation.MixedGrowth.Chords.Rotation.Christoffel

def exampleTest (L k h:ℕ) (up:Bool):Bool:=
  let v:=((word k L).drop 1).take (L-2)
  let C:=matrixWord (v.take h)
  let M:=(matrixWord v).merge (swapWord (!up))
  decide (v.reverse=v ∧ 0<C.b ∧ 0<C.c) && traceTest (C.b*C.c) (M.a+M.d) L up


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example11:exampleTest 11 2 4 false=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example16:exampleTest 16 3 9 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example21:exampleTest 21 4 10 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example26:exampleTest 26 5 10 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example31:exampleTest 31 6 12 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example36:exampleTest 36 7 3 true=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example67:exampleTest 67 13 10 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example98:exampleTest 98 19 10 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example129:exampleTest 129 25 11 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example160:exampleTest 160 31 11 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example191:exampleTest 191 37 14 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example222:exampleTest 222 43 15 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example413:exampleTest 413 80 15 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example635:exampleTest 635 123 15 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example1048:exampleTest 1048 203 16 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example1683:exampleTest 1683 326 15 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example2731:exampleTest 2731 529 16 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example3779:exampleTest 3779 732 20 true=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example6510:exampleTest 6510 1261 17 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example10289:exampleTest 10289 1993 17 false=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem example14068:exampleTest 14068 2725 19 false=true:=by decide +kernel
#print axioms example14068
end MinkowskiSeparation.Swaps.Distortion
