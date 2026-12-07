import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [389, 5, 3, 67, 11, 3, 5, 13, 3, 77834914684644028, 17, 3, 683, 7, 3, 11, 5, 3, 113, 37, 3, 5, 29, 3, 103, 61022850835822076, 3, 7, 457, 3, 43, 5, 3, 13, 7, 3, 5, 11, 3, 19, 53, 3, 32192851462859607, 61, 3, 571, 5, 3, 7, 8740884522492013, 3, 5, 85328901650534797, 3, 55471387879356347, 7, 3, 127, 19, 3, 331, 5, 3, 41, 85881574147603591, 3, 5, 58964095928899753, 3, 7, 11, 3, 13, 43, 3, 29072895664639876, 5, 3, 17, 23, 3, 5, 137, 3, 73, 13, 3, 499, 64743947706985521, 3, 7, 5, 3, 37, 293, 3, 5, 7, 3, 59, 31, 3, 23, 11, 3, 35356513349043171, 5, 3, 51342656236800782, 29, 3, 5, 17, 3, 11, 19, 3, 61397958756709473, 7, 3, 7692292125348793, 5, 3, 227, 13, 3, 5, 103]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58982 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58982 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 471857≤d) (hi : d<472881) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58982+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
