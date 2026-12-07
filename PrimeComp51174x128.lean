import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 3, 7, 31, 3, 23354829221563593, 38855005569595016, 3, 71, 5, 3, 271, 43, 3, 5, 13, 3, 33050602047996071, 541, 3, 37, 23, 3, 7, 5, 3, 149, 45078155086702173, 3, 5, 7, 3, 17, 64696942234986945, 3, 11, 229, 3, 19, 5, 3, 13, 39985256366518930, 3, 5, 10432213130243956, 3, 45949256286057973, 22713427852297669, 3, 47, 7, 3, 37898461798587562, 5, 3, 18373483460704102, 11, 3, 5, 59, 3, 47224258868665634, 60605503690099898, 3, 7, 17, 3, 11, 5, 3, 47601860192622704, 7, 3, 5, 37007840040228398, 3, 47801756448105135, 263, 3, 13, 41, 3, 17, 5, 3, 7, 29, 3, 5, 11, 3, 337, 7, 3, 19, 31, 3, 43, 5, 3, 11, 311, 3, 5, 3658856503330296, 3, 7, 14877032877839460, 3, 53, 54483352359958046, 3, 23, 5, 3, 29, 17, 3, 5, 32895125109939057, 3, 41, 11, 3, 37632847970702848, 28710684690686264, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51174 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51174 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 409393≤d) (hi : d<410417) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51174+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
