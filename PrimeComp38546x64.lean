import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [401, 113, 3, 59, 67, 3, 179, 5, 3, 7, 167, 3, 5, 11, 3, 21970181825358517, 7, 3, 53, 9610370286739107, 3, 15301803427510569, 5, 3, 11, 16363090175519954, 3, 5, 421, 3, 7, 19, 3, 13, 5463485677124147, 3, 257, 5, 3, 5809796199807936, 41, 3, 5, 21629468169280172, 3, 23, 11, 3, 283, 24555372828063039, 3, 7, 5, 3, 10815079233177820, 27683381471996037, 3, 5, 7, 3, 25002903697663755, 19183367058730847, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38546 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38546 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 308369≤d) (hi : d<308881) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38546+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
