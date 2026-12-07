import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 22021370389319623, 7, 3, 11, 36093217013997599, 3, 948385931260752, 5, 3, 3749442350019532, 13, 3, 5, 11323170512376083, 3, 7, 173, 3, 19, 38170603069113526, 3, 6653087698041230, 5, 3, 29, 11, 3, 5, 367, 3, 331, 17, 3, 10451071354865000, 71, 3, 7, 5, 3, 7263984149380544, 7818155412642268, 3, 5, 7, 3, 79, 569, 3, 17, 13, 3, 15449638927900530, 5, 3, 281, 35709139006805326, 3, 5, 11, 3, 4634281562944924, 19531686671738841, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42130 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42130 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 337041≤d) (hi : d<337553) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42130+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
