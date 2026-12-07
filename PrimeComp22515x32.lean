import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [281, 3, 5783817192231026, 5, 3, 1373002204406442, 11, 3, 5, 13, 3, 307, 17, 3, 806727131757129, 4438444515112528, 3, 7, 5, 3, 1622697118298783, 3436987122604819, 3, 5, 7, 3, 19, 3368237995821965, 3, 17, 5753654407777928, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22515 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22515 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 180121≤d) (hi : d<180377) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22515+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
