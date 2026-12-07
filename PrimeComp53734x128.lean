import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 33697619323412868, 9850659570144606, 3, 5, 11, 3, 57592270971015217, 62177619020085123, 3, 60198104487539109, 7, 3, 37, 5, 3, 11, 73050701398190044, 3, 5, 107, 3, 17, 58299777860071847, 3, 7, 7692772253092819, 3, 47, 5, 3, 43260101052527672, 7, 3, 5, 443, 3, 23, 11, 3, 27724954209609525, 53, 3, 19, 5, 3, 7, 31, 3, 5, 29, 3, 74699642021887200, 7, 3, 13, 17, 3, 157, 5, 3, 101, 19, 3, 5, 13507972869228178, 3, 7, 13, 3, 78519470651645131, 11, 3, 17, 5, 3, 73, 547, 3, 5, 20928631028999267, 3, 11, 23, 3, 32692767685534748, 557, 3, 7, 5, 3, 56018598215919255, 67, 3, 5, 7, 3, 37830385345380140, 127, 3, 19, 599, 3, 7686614757679578, 5, 3, 23, 13, 3, 5, 39664114510680452, 3, 43647047521730591, 97, 3, 11, 7, 3, 43, 5, 3, 76852242347133167, 47, 3, 5, 46137386918102394, 3, 107]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53734 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53734 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 429873≤d) (hi : d<430897) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53734+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
