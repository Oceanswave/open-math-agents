import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 11, 101, 3, 443, 13, 3, 1188432075244030, 5, 3, 31, 17, 3, 5, 30861364033789998, 3, 59, 21660149592360852, 3, 53, 7, 3, 32198960121238124, 5, 3, 31641316735458825, 5886261902957983, 3, 5, 61, 3, 13, 307, 3, 7, 263, 3, 19, 5, 3, 2453911271386514, 7, 3, 5, 13, 3, 43, 271, 3, 12073555366101772, 602177267516911, 3, 20476274731294158, 5, 3, 7, 11, 3, 5, 27909876111629638, 3, 479, 7, 3, 2222779506840225, 9246347886505303, 3, 11, 5, 3, 13, 109, 3, 5, 151, 3, 7, 41, 3, 17, 23, 3, 34258244830914500, 5, 3, 419, 41783794593744440, 3, 5, 11, 3, 179, 29, 3, 19, 157, 3, 7, 5, 3, 11, 16353918755838276, 3, 5, 7, 3, 31086332103063383, 293, 3, 13, 37, 3, 83, 5, 3, 47, 3752515018718023, 3, 5, 24915215928624738, 3, 29, 11, 3, 33155803990085540]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44902 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 359217≤d) (hi : d<360241) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44902+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
