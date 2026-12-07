import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 37, 3, 313, 5, 3, 59, 7, 3, 5, 67, 3, 2442970757730633, 17, 3, 73, 19, 3, 13, 5, 3, 7, 3073030121612564, 3, 5, 23, 3, 884503108617066, 7, 3, 17, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22259 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22259 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 178073≤d) (hi : d<178329) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22259+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
