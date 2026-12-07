import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 615163319917486, 5627709040824198, 3, 11, 7, 3, 11251229659143114, 5, 3, 7113116262216529, 11048894834264776, 3, 5, 1545453025086964, 3, 2973172021019805, 13, 3, 7, 233, 3, 251, 5, 3, 17, 7, 3, 5, 61, 3, 9723784720390089]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28435 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28435 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 227481≤d) (hi : d<227737) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28435+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
