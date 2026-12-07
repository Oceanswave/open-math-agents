import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 113, 3, 43, 17, 3, 11, 5008110658120548, 3, 7, 5, 3, 29, 2079116618137865, 3, 5, 7, 3, 2333467768492647, 19, 3, 17, 59, 3, 37, 5, 3, 6225652865426207, 11, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24307 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24307 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 194457≤d) (hi : d<194713) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24307+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
