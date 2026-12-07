import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 17, 103, 3, 4041150964534025, 4481606819106052, 3, 23, 5, 3, 19, 211, 3, 5, 4576745961897557, 3, 199, 4402470439230795, 3, 11, 7, 3, 13, 5, 3, 2962898174423618, 67, 3, 5, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22643 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22643 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 181145≤d) (hi : d<181401) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22643+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
