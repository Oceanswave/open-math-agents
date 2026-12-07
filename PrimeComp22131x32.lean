import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [47, 3, 5, 13, 3, 11, 409, 3, 4366291187725089, 7, 3, 19, 5, 3, 29, 23, 3, 5, 37, 3, 4432271775745096, 4299936544035999, 3, 7, 421, 3, 3146114961204107, 5, 3, 13, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22131 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22131 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 177049≤d) (hi : d<177305) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22131+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
