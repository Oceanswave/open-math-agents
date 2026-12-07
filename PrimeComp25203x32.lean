import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 11, 7, 3, 5, 7754743142947394, 3, 139, 101, 3, 43, 13, 3, 67, 5, 3, 7, 4159948537434616, 3, 5, 373, 3, 965517702466150, 7, 3, 281472631625913, 17, 3, 97, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25203 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25203 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 201625≤d) (hi : d<201881) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25203+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
