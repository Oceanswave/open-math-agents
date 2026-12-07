import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 23, 3, 32238513503473318, 23844186467356198, 3, 7, 13535332444640546, 3, 19, 5, 3, 211, 7, 3, 5, 11, 3, 51369233172353952, 97, 3, 59, 52678493568896138, 3, 13, 5, 3, 7, 19, 3, 5, 197, 3, 17, 7, 3, 58811417997964222, 13, 3, 16912918865691854, 5, 3, 31, 373, 3, 5, 53376202636624876, 3, 7, 11, 3, 71, 173, 3, 37, 5, 3, 15462580808501520, 193, 3, 5, 50562080327308691, 3, 13, 3243052688229501, 3, 19, 17, 3, 7, 5, 3, 619, 31, 3, 5, 7, 3, 52527149271219920, 58733455289764753, 3, 21824677499252726, 11, 3, 17, 5, 3, 32144287214240570, 8895333033147828, 3, 5, 37, 3, 11, 67, 3, 43, 7, 3, 2185029712134606, 5, 3, 13, 52990228763275189, 3, 5, 79, 3, 14696964531668694, 9011950742787841, 3, 7, 55442642489508088, 3, 631, 5, 3, 557, 7, 3, 5, 223, 3, 19, 65340231020490211, 3, 11, 42427815155357101]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50918 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50918 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 407345≤d) (hi : d<408369) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50918+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
