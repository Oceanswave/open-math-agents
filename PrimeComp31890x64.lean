import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [6981153800111488, 3, 4309876565938255, 5, 3, 31, 109, 3, 5, 6076866449239045, 3, 15096971384648991, 1256176852477676, 3, 11, 7, 3, 47, 5, 3, 13, 17, 3, 5, 13000483868919283, 3, 11006801000271667, 37, 3, 7, 11209287293957886, 3, 43, 5, 3, 97, 7, 3, 5, 179, 3, 467, 10662005916748387, 3, 12833489022701160, 449, 3, 11, 5, 3, 7, 59, 3, 5, 23, 3, 19, 7, 3, 13, 233, 3, 4376600812742572, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31890 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31890 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 255121≤d) (hi : d<255633) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31890+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
