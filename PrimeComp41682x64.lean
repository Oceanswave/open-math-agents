import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [25080078519595216, 3, 7, 37, 3, 18472825160588954, 5, 3, 197, 7, 3, 5, 11, 3, 23, 83, 3, 13, 271, 3, 41, 5, 3, 7, 109, 3, 5, 21871077726723318, 3, 113, 7, 3, 9545082275459348, 80910699006980, 3, 34428505129267781, 5, 3, 17, 9667745180826947, 3, 5, 23218472493401282, 3, 7, 11, 3, 167, 47, 3, 32306795820021874, 5, 3, 59, 233, 3, 5, 71, 3, 30964906618207459, 23, 3, 53, 521]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41682 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41682 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 333457≤d) (hi : d<333969) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41682+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
