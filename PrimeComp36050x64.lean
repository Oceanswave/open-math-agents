import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 11, 3, 5, 948110327728698, 3, 7, 13, 3, 17, 19376827211091377, 3, 11, 5, 3, 29, 8305204244959124, 3, 5, 19, 3, 59, 19739672510738400, 3, 131, 191, 3, 7, 5, 3, 31, 13760991626123219, 3, 5, 7, 3, 11457953150908005, 1338983636617068, 3, 61, 47, 3, 173, 5, 3, 11, 13, 3, 5, 107, 3, 337, 11416396929715609, 3, 10264776017656782, 7, 3, 19, 5, 3, 17, 31, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36050 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36050 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 288401≤d) (hi : d<288913) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36050+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
