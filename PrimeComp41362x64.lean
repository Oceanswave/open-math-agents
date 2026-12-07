import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 11, 3, 149, 199, 3, 7, 19, 3, 29, 5, 3, 11, 7, 3, 5, 109, 3, 31, 43, 3, 71, 5438245811792060, 3, 13, 5, 3, 7, 137, 3, 5, 30405950232424986, 3, 61, 7, 3, 227, 13, 3, 8554445556214280, 5, 3, 1635086352887334, 17075120546356746, 3, 5, 257, 3, 7, 31, 3, 17, 41, 3, 5908561284974908, 5, 3, 23, 17207005174889419, 3, 5, 283, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41362 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41362 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 330897≤d) (hi : d<331409) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41362+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
