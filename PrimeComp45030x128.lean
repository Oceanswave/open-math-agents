import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 12053452684169360, 5, 3, 17, 11004761029571834, 3, 5, 31, 3, 409, 9037201534965712, 3, 7, 89, 3, 277, 5, 3, 73, 7, 3, 5, 23, 3, 19, 20006403908637451, 3, 547, 11, 3, 39220422619637699, 5, 3, 7, 13, 3, 5, 17, 3, 11, 7, 3, 24898397297264926, 19, 3, 23, 5, 3, 43, 15202289608814164, 3, 5, 29, 3, 7, 107, 3, 37, 137, 3, 13, 5, 3, 367, 30967879364219237, 3, 5, 79, 3, 31, 28093953855888579, 3, 11, 13, 3, 7, 5, 3, 509, 313, 3, 5, 7, 3, 67, 61, 3, 39808446513158001, 17, 3, 15254320876132115, 5, 3, 9936833052560264, 11, 3, 5, 38180907853123982, 3, 13, 19, 3, 89, 7, 3, 11, 5, 3, 331, 239, 3, 5, 13, 3, 23, 71, 3, 7, 601, 3, 33634758662163137, 5, 3, 46204868642194188, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45030 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45030 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 360241≤d) (hi : d<361265) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45030+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
