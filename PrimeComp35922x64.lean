import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [193, 3, 13686128576982651, 31, 3, 13, 5, 3, 7, 20422215367140948, 3, 5, 103, 3, 19, 7, 3, 241, 13, 3, 15499949153118654, 5, 3, 269, 23, 3, 5, 29, 3, 7, 11, 3, 383, 19, 3, 17, 5, 3, 13364125334582659, 8260012674216858, 3, 5, 43, 3, 13, 53, 3, 23, 83, 3, 7, 5, 3, 12291556517069883, 449, 3, 5, 7, 3, 12821964709934006, 5751965728213352, 3, 14144278760312453, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35922 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35922 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 287377≤d) (hi : d<287889) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35922+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
