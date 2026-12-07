import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 11, 3, 10692004503593138, 23, 3, 7, 5, 3, 349, 53, 3, 5, 7, 3, 47, 44375336844190006, 3, 271, 19, 3, 59124821314567938, 5, 3, 409, 79, 3, 5, 277, 3, 37, 17, 3, 29, 7, 3, 58933167938497477, 5, 3, 69151023972584665, 13, 3, 5, 83, 3, 11, 13707759896575464, 3, 7, 52939856333075018, 3, 31, 5, 3, 44359843165037356, 7, 3, 5, 73, 3, 35698345069661620, 71, 3, 53, 49515806410327992, 3, 13, 5, 3, 7, 58865118707738506, 3, 5, 23, 3, 75620205340770760, 7, 3, 11, 13, 3, 20503280959411194, 5, 3, 22990583043082776, 51006111616770401, 3, 5, 101, 3, 7, 29, 3, 269, 353, 3, 23, 5, 3, 17, 11, 3, 5, 27487718213884728, 3, 13, 59, 3, 613, 41, 3, 7, 5, 3, 19, 137, 3, 5, 7, 3, 29, 70626475510133940, 3, 229, 421, 3, 83, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53606 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53606 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 428849≤d) (hi : d<429873) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53606+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
