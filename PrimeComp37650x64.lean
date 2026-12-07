import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [359, 3, 7, 5, 3, 16650281713227747, 13, 3, 5, 7, 3, 31, 503, 3, 59, 19, 3, 541, 5, 3, 24454588094225995, 23, 3, 5, 17, 3, 14799779091714074, 73, 3, 11, 7, 3, 13, 5, 3, 103, 3389637631188819, 3, 5, 29, 3, 17, 31, 3, 7, 13, 3, 25586385293406154, 5, 3, 10131650910695597, 7, 3, 5, 107, 3, 25329204435019488, 2012198630341155, 3, 5589668073108401, 14262470015430902, 3, 11, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37650 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37650 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 301201≤d) (hi : d<301713) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37650+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
