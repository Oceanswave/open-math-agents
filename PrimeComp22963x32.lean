import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 1954634728106983, 41, 3, 31, 5, 3, 1596609015360079, 127, 3, 5, 23, 3, 5795458259471860, 47, 3, 13, 7, 3, 53, 5, 3, 764942271127028, 17, 3, 5, 353, 3, 193, 13, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22963 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22963 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 183705≤d) (hi : d<183961) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22963+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
