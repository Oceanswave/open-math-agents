import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [53, 29, 3, 5, 7, 3, 2087619576148250, 2596946647876501, 3, 13450806997691580, 13, 3, 19, 5, 3, 17, 11, 3, 5, 13817879841107570, 3, 10235645611808307, 101, 3, 79, 7, 3, 11, 5, 3, 29, 19, 3, 5, 107, 3, 13, 229, 3, 7, 193, 3, 59, 5, 3, 14368969180775733, 7, 3, 5, 11, 3, 3584830472194625, 71, 3, 7162212388069208, 14477077976082369, 3, 211, 5, 3, 7, 7339332362727596, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31250 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31250 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 250001≤d) (hi : d<250513) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31250+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
