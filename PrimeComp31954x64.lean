import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 14389924762189484, 3152722139732348, 3, 5, 11, 3, 7, 13, 3, 9988220291430060, 19, 3, 23, 5, 3, 11, 251, 3, 5, 229, 3, 29, 349, 3, 17, 13012786176283909, 3, 7, 5, 3, 41, 83, 3, 5, 7, 3, 37, 11, 3, 311, 3415773669480741, 3, 13825999821137455, 5, 3, 59, 13, 3, 5, 8465365110218321, 3, 2810222146801853, 3391504500232359, 3, 163, 7, 3, 71, 5, 3, 5251131553793890, 15850730797416885, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31954 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31954 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 255633≤d) (hi : d<256145) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31954+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
