import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 18599722089256908, 3, 2742594371576851, 11, 3, 6451510033473068, 7, 3, 13, 5, 3, 29, 313, 3, 5, 53, 3, 22523887323240530, 19820433650045279, 3, 7, 13, 3, 37, 5, 3, 10853625118399752, 7, 3, 5, 23487638438759676, 3, 43, 59, 3, 19, 11, 3, 21670047898064211, 5, 3, 7, 491, 3, 5, 151, 3, 11, 7, 3, 23, 11555904495404394, 3, 317, 5, 3, 431, 47, 3, 5, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40402 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40402 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 323217≤d) (hi : d<323729) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40402+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
