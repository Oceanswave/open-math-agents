import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 17, 3, 29, 7, 3, 11, 23941296478694920, 3, 12513988752849183, 5, 3, 25950513954892903, 31788539248620005, 3, 5, 18673806320869709, 3, 7, 36989051883615759, 3, 28086134287698561, 20617186899117850, 3, 67, 5, 3, 317, 11, 3, 5, 419, 3, 21689480195235876, 43, 3, 24193876094445300, 188343187188574, 3, 7, 5, 3, 28776928676550509, 271, 3, 5, 7, 3, 39402623740517761, 26856732203922839, 3, 31, 17, 3, 13, 5, 3, 21713331559801858, 109, 3, 5, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43282 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43282 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 346257≤d) (hi : d<346769) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43282+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
