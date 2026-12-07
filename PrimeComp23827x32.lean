import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 2352995258434835, 3, 6070578868227122, 1235039793788426, 3, 7, 31, 3, 13, 5, 3, 269, 7, 3, 5, 4797252084910027, 3, 2783170474865509, 71, 3, 2653487680275003, 13, 3, 11, 5, 3, 7, 29, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23827 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23827 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 190617≤d) (hi : d<190873) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23827+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
