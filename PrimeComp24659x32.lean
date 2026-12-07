import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2341345863460369, 7, 3, 1242503510113926, 5, 3, 37, 11, 3, 5, 13, 3, 5185746256518381, 31, 3, 7, 307, 3, 11, 5, 3, 1462490515144837, 7, 3, 5, 59, 3, 17, 41, 3, 263, 1545224622292748]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24659 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24659 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 197273≤d) (hi : d<197529) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24659+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
