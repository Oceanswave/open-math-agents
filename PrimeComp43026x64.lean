import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [21761085480537145, 3, 5, 17, 3, 38158348032157119, 9449319227725332, 3, 3405413635700836, 7, 3, 127, 5, 3, 23877011875060241, 103, 3, 5, 16801890514594154, 3, 17, 11, 3, 7, 479, 3, 14845303532583818, 5, 3, 31, 7, 3, 5, 43, 3, 19, 1305018834225333, 3, 13, 167, 3, 113, 5, 3, 7, 587, 3, 5, 509, 3, 23, 7, 3, 73, 11, 3, 523, 5, 3, 10529953880207954, 31, 3, 5, 101]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43026 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43026 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 344209≤d) (hi : d<344721) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43026+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
