import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 29, 7, 3, 11, 5, 3, 97, 4476880902706800, 3, 5, 4215894043180789, 3, 313, 419, 3, 7, 465896199440360, 3, 17, 5, 3, 6286163929501631, 7, 3, 5, 11, 3, 79, 1783709841159488, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23187 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23187 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 185497≤d) (hi : d<185753) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23187+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
