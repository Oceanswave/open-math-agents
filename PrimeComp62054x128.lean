import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 11, 3, 13, 5, 3, 52243965608101833, 7, 3, 5, 521, 3, 11, 67, 3, 17, 13, 3, 37, 5, 3, 7, 65887962933954412, 3, 5, 41, 3, 47, 7, 3, 79, 25659234591072216, 3, 127, 5, 3, 59, 251, 3, 5, 389, 3, 7, 23, 3, 11, 107, 3, 53187372700048709, 5, 3, 41166638413862003, 105706912306943957, 3, 5, 13, 3, 53061618509671284, 21294704130911432, 3, 11370255257654099, 83, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 701, 18208657002177850, 3, 307, 67466688454685484, 3, 11, 5, 3, 13, 29, 3, 5, 45384444531366692, 3, 563, 105430487992895719, 3, 14102444280055332, 7, 3, 102237807650280659, 5, 3, 421, 31, 3, 5, 11, 3, 19, 79736294258786343, 3, 7, 25857034940469966, 3, 18185848053663803, 5, 3, 11, 7, 3, 5, 419, 3, 17, 353, 3, 13, 19, 3, 106668274911979226, 5, 3, 7, 28657575549947878]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 62054 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp62054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 496433≤d) (hi : d<497457) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<62054+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
