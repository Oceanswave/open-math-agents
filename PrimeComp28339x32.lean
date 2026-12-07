import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 17, 3, 5, 7422086804672625, 3, 297678317552992, 9703828723675657, 3, 7, 337, 3, 2374626135606886, 5, 3, 19, 7, 3, 5, 307, 3, 13, 11, 3, 2991877369046038, 37, 3, 5768853509518531, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28339 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28339 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 226713≤d) (hi : d<226969) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28339+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
