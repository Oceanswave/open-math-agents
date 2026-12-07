import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 11, 5, 3, 2676885686087870, 3259273632409775, 3, 5, 913051307321369, 3, 4055475932783991, 19, 3, 7, 39862381746183, 3, 1810102410535711, 5, 3, 73, 7, 3, 5, 11, 3, 23858823602884, 5178043280824422, 3, 199, 4711469395703618, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22035 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22035 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 176281≤d) (hi : d<176537) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22035+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
