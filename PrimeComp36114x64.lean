import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [12830996017812025, 3, 9350740297570887, 11, 3, 7, 101, 3, 13, 5, 3, 4913124928353951, 7, 3, 5, 20755731992002462, 3, 4670043939036508, 181, 3, 467, 13, 3, 47, 5, 3, 7, 3703738239156202, 3, 5, 17, 3, 11147117758260865, 7, 3, 22431628995023502, 11, 3, 29, 5, 3, 20991122517446561, 9096052037701196, 3, 5, 9153027203564190, 3, 7, 23272230967467306, 3, 19, 349, 3, 41, 5, 3, 14726957509148015, 14348798860423415, 3, 5, 13, 3, 23, 1460861219435701]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36114 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36114 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 288913≤d) (hi : d<289425) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36114+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
