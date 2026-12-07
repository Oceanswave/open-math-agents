import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 41, 3, 6350741719420268, 199, 3, 37, 5, 3, 17, 30557171967082124, 3, 5, 19, 3, 13, 15829842962890424, 3, 487, 7, 3, 83, 5, 3, 61, 67, 3, 5, 13, 3, 8557717213761027, 7692323553444517, 3, 7, 6550712708182321, 3, 433, 5, 3, 43, 7, 3, 5, 17, 3, 101, 16092213266581073, 3, 31, 59, 3, 19, 5, 3, 7, 11, 3, 5, 73, 3, 17, 7, 3, 409, 1998160234485394, 3, 11, 5, 3, 12521352043687008, 19, 3, 5, 34751653280293813, 3, 7, 34509384588456483, 3, 521, 31, 3, 55421959552302, 5, 3, 23, 61, 3, 5, 11, 3, 21751340525569940, 12246882398329515, 3, 13, 17, 3, 7, 5, 3, 11, 1896047165160803, 3, 5, 7, 3, 97, 13, 3, 19, 36973777221623153, 3, 17, 5, 3, 103, 29, 3, 5, 71, 3, 281, 11, 3, 373, 7, 3, 173]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 43750 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43750 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<351025) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<43750+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
