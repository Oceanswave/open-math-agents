import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 5, 23, 3, 157, 7, 3, 13533596389658382, 14055502889727747, 3, 11, 5, 3, 53, 41, 3, 5, 17, 3, 7, 83, 3, 181, 73, 3, 23, 5, 3, 6169548150048981, 13, 3, 5, 11, 3, 17, 24903376663813230, 3, 167, 113, 3, 7, 5, 3, 11, 18499570763146576, 3, 5, 7, 3, 13122982662814108, 1067690238489873, 3, 47, 8960692238997214, 3, 13, 5, 3, 4699362403281953, 22276681417297905, 3, 5, 4481630855177459]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39186 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39186 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 313489≤d) (hi : d<314001) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39186+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
