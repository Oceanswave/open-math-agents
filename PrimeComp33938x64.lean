import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 11, 3, 19, 7, 3, 16504289547902795, 23, 3, 59, 5, 3, 11, 13, 3, 5, 61, 3, 7, 3012675169491141, 3, 107, 19, 3, 97, 5, 3, 163, 13402017915125865, 3, 5, 9496375436132034, 3, 15520421089204028, 11, 3, 191, 47, 3, 7, 5, 3, 17179463201597907, 14762125273442144, 3, 5, 7, 3, 43, 8494902891201871, 3, 37, 13, 3, 193, 5, 3, 431, 4854195864120244, 3, 5, 101, 3, 7702597795385384]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33938 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33938 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 271505≤d) (hi : d<272017) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33938+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
