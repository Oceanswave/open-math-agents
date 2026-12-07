import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 19, 3, 5, 14686986490192511, 3, 23, 7, 3, 440778883000980, 1752001745559465, 3, 14391407114379942, 5, 3, 17, 4044997876325850, 3, 5, 47, 3, 7, 10861975564068095, 3, 29, 6305268517248689, 3, 1529749906748917, 5, 3, 2324120193170170, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30995 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30995 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 247961≤d) (hi : d<248217) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30995+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
