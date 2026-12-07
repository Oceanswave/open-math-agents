import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [65008487780820909, 79, 3, 43, 7, 3, 11, 5, 3, 43773166529320527, 17450961844364406, 3, 5, 643, 3, 17, 23, 3, 7, 431, 3, 89, 5, 3, 79239029711996638, 7, 3, 5, 11, 3, 81592088095169018, 13, 3, 1076866750844510, 37, 3, 73, 5, 3, 7, 50785292690665500, 3, 5, 58813580099192830, 3, 58936017041875575, 7, 3, 283, 17, 3, 53, 5, 3, 33811438508407371, 36635715790422462, 3, 5, 71, 3, 7, 11, 3, 22362385821992010, 167, 3, 17, 5, 3, 47, 13, 3, 5, 50998656921528181, 3, 19, 45530236553028394, 3, 59271133742157558, 60315124760545101, 3, 7, 5, 3, 31, 23, 3, 5, 7, 3, 3505858934299698, 25412004438551380, 3, 34430584975913058, 11, 3, 13, 5, 3, 73566264420273225, 17, 3, 5, 73603440139074760, 3, 11, 599, 3, 23, 7, 3, 47367192628235182, 5, 3, 29, 31, 3, 5, 163, 3, 5975952428002962, 337, 3, 7, 347, 3, 139, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55526 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55526 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 444209≤d) (hi : d<445233) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55526+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
