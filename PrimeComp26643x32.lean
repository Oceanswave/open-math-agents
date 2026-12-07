import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 13, 11, 3, 5, 1172383648849153, 3, 8100904529120805, 13409872470725, 3, 23, 7, 3, 11, 5, 3, 3369550470685970, 6455881623981433, 3, 5, 19, 3, 8155348705437570, 4643753003173940, 3, 7, 5922422443815580, 3, 379, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26643 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26643 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 213145≤d) (hi : d<213401) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26643+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
