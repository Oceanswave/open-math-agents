import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4378794998923393, 3, 32937962933268476, 13, 3, 587, 36200567589260871, 3, 7, 5, 3, 31316981493601789, 17, 3, 5, 7, 3, 71, 29, 3, 11, 8366636495675710, 3, 14611817643305141, 5, 3, 113, 2874243602602540, 3, 5, 211, 3, 41976466236167741, 41056646413891464, 3, 599, 7, 3, 59, 5, 3, 19, 11, 3, 5, 37, 3, 29, 367, 3, 7, 557, 3, 11, 5, 3, 26739165076337986, 7, 3, 5, 19, 3, 4639186975633619, 17, 3, 42309289514140183, 13365534872389871, 3, 13, 5, 3, 7, 32505445347968114, 3, 5, 11, 3, 23, 7, 3, 17, 13, 3, 11555547388550036, 5, 3, 11, 137, 3, 5, 31, 3, 7, 53, 3, 6238783778862715, 43, 3, 19, 5, 3, 41, 35603200919059626, 3, 5, 29, 3, 13, 11, 3, 33972337095165448, 251, 3, 7, 5, 3, 45428664728509030, 19, 3, 5, 7, 3, 16551194804456063, 23, 3, 4069989823964889, 3482690127071493, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45414 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45414 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 363313≤d) (hi : d<364337) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45414+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
