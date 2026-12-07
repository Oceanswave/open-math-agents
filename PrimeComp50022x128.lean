import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23, 3, 157, 41, 3, 8577235184937004, 5, 3, 31, 40121540456422468, 3, 5, 19, 3, 613, 27221311778982377, 3, 10023611427970845, 12355238907344656, 3, 7, 5, 3, 13, 71, 3, 5, 7, 3, 19429471892789642, 53223145114392306, 3, 11, 40668896945952225, 3, 40534636852542878, 5, 3, 54432133868722145, 31, 3, 5, 97, 3, 41, 17, 3, 181, 7, 3, 19, 5, 3, 37529533800581369, 11, 3, 5, 167, 3, 521, 21979649844393212, 3, 7, 38843062746787077, 3, 11, 5, 3, 22538717131037893, 7, 3, 5, 6806504580078927, 3, 47, 13, 3, 109, 487, 3, 163, 5, 3, 7, 26515224225641567, 3, 5, 11, 3, 43, 7, 3, 23, 587, 3, 71, 5, 3, 11, 37, 3, 5, 233, 3, 7, 34919359245861114, 3, 19, 29, 3, 53322082053633792, 5, 3, 17, 13, 3, 5, 31665850797647925, 3, 67, 11, 3, 467, 22496192869468072, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50022 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50022 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 400177≤d) (hi : d<401201) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50022+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
