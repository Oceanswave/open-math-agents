import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 13, 3, 11, 41, 3, 5754343955317991, 5, 3, 10559522193569701, 317, 3, 5, 37, 3, 71, 59, 3, 15467760374588509, 7, 3, 7100026159519128, 5, 3, 1306880774579920, 11, 3, 5, 23, 3, 241, 12535061347093685, 3, 7, 17, 3, 11, 5, 3, 11276308785448461, 7, 3, 5, 8586833967318163, 3, 31, 7096148648167074, 3, 443, 131, 3, 17, 5, 3, 7, 503, 3, 5, 11, 3, 12871625902251058, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31570 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31570 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 252561≤d) (hi : d<253073) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31570+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
