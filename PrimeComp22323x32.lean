import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 5694916590583249, 4980936175451586, 3, 5, 7, 3, 227, 19, 3, 11, 5209506604833640, 3, 4022527517123020, 5, 3, 17, 367, 3, 5, 4673167323141540, 3, 53, 31, 3, 3146623152526512, 7, 3, 1671266546514719, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22323 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22323 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 178585≤d) (hi : d<178841) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22323+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
