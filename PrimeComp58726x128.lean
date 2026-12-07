import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 59, 5, 3, 4774517473044255, 73054589782688836, 3, 5, 547, 3, 7, 17, 3, 23, 311, 3, 13, 5, 3, 233, 24561323914276059, 3, 5, 83892990047322473, 3, 89, 307, 3, 17, 11, 3, 7, 5, 3, 64298497650761293, 11377654854919825, 3, 5, 7, 3, 11, 229, 3, 22868227690873501, 80502850593541626, 3, 29, 5, 3, 67217166070198305, 68085507241003050, 3, 5, 37, 3, 13, 421, 3, 67, 7, 3, 35101098997210894, 5, 3, 137, 47, 3, 5, 13, 3, 647, 43, 3, 7, 103, 3, 53868076718554761, 5, 3, 17, 7, 3, 5, 19956609947507259, 3, 4247796768558251, 19, 3, 15006393152554519, 61810998214614913, 3, 419, 5, 3, 7, 11, 3, 5, 43780200433828514, 3, 41502372884249402, 7, 3, 197, 29, 3, 11, 5, 3, 461, 65590737363434990, 3, 5, 17, 3, 7, 61, 3, 223, 59, 3, 73, 5, 3, 19, 67, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58726 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58726 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 469809≤d) (hi : d<470833) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58726+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
