import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 61, 83272640273914834, 3, 163, 5, 3, 65832351178027096, 13, 3, 5, 23, 3, 7, 7855271463387378, 3, 49890863276169590, 19, 3, 349, 5, 3, 101051971096969283, 17681849088193689, 3, 5, 113, 3, 41, 59, 3, 109, 11, 3, 7, 5, 3, 43, 131, 3, 5, 7, 3, 11, 45812204019148234, 3, 457, 13, 3, 17, 5, 3, 63652533357984852, 263, 3, 5, 90672164881533792, 3, 58727018787357035, 64761135685414461, 3, 61395490820427070, 7, 3, 73, 5, 3, 10329806359835652, 53941753021203866, 3, 5, 79757170300451240, 3, 13, 19, 3, 7, 293, 3, 83, 5, 3, 107, 7, 3, 5, 13, 3, 47, 593, 3, 82657082681571665, 38167389821592416, 3, 109010380400649935, 5, 3, 7, 11, 3, 5, 73074975289496055, 3, 23, 7, 3, 311, 15958729478098829, 3, 11, 5, 3, 13, 149, 3, 5, 83833889323660953, 3, 7, 89, 3, 677, 37, 3, 103958872110438881, 5, 3, 277]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59878 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59878 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 479025≤d) (hi : d<480049) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59878+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
