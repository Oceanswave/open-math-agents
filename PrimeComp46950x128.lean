import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [41, 3, 11, 5, 3, 7, 17, 3, 5, 43465204712601407, 3, 31, 7, 3, 13, 179, 3, 401, 5, 3, 11962479073162044, 613, 3, 5, 11, 3, 7, 13, 3, 49257965104671215, 25854634539440056, 3, 16848196376937416, 5, 3, 11, 23, 3, 5, 313, 3, 41, 31, 3, 19, 79, 3, 7, 5, 3, 38591363513653241, 1021042746913009, 3, 5, 7, 3, 32545464943465583, 11, 3, 23, 46692479881381704, 3, 49608446390404776, 5, 3, 43, 13, 3, 5, 240059866204880, 3, 73, 113, 3, 17, 7, 3, 29, 5, 3, 1429345523404528, 251, 3, 5, 139, 3, 571, 39291115326466071, 3, 7, 11, 3, 13, 5, 3, 59, 7, 3, 5, 13795697573696245, 3, 11, 38216354613349, 3, 31, 13, 3, 97, 5, 3, 7, 383, 3, 5, 71, 3, 14900440549987517, 7, 3, 61, 19, 3, 4946080657353702, 5, 3, 17, 49932297046705408, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46950 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46950 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 375601≤d) (hi : d<376625) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46950+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
