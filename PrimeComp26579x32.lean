import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [2503646189969250, 11, 3, 29, 5, 3, 7, 53, 3, 5, 37, 3, 11, 7, 3, 31, 137, 3, 5080484409090325, 5, 3, 9464050682630779, 139, 3, 5, 331, 3, 7, 17, 3, 1923460446002578, 8079260006579689]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26579 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26579 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 212633≤d) (hi : d<212889) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26579+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
