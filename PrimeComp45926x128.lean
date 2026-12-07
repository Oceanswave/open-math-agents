import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 461, 3, 11, 19, 3, 40755879266036642, 5, 3, 89, 17, 3, 5, 227, 3, 467, 157, 3, 199, 37126764063838990, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 31944837676948889, 109, 3, 27967792894693210, 47, 3, 11, 5, 3, 24879694566632033, 41, 3, 5, 31, 3, 61, 16637329695720120, 3, 23, 7, 3, 37, 5, 3, 28740582706363828, 41207382331352343, 3, 5, 11, 3, 43347392895709767, 17, 3, 7, 97, 3, 263, 5, 3, 11, 7, 3, 5, 71, 3, 379, 13, 3, 17, 113, 3, 41, 5, 3, 7, 35667638717742725, 3, 5, 37, 3, 15656812489633640, 7, 3, 45256769511719213, 23, 3, 557, 5, 3, 19, 43, 3, 5, 11315928576546196, 3, 7, 61, 3, 37680361828435738, 257, 3, 53, 5, 3, 439, 13, 3, 5, 19, 3, 39534810362941042, 79, 3, 137, 11, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45926 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45926 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 367409≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45926+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
