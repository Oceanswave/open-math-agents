import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 47, 23, 3, 9157589136107508, 89, 3, 293, 5, 3, 7, 277, 3, 5, 19, 3, 229, 7, 3, 43, 11, 3, 73, 5, 3, 23, 17, 3, 5, 10572520256265174, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30355 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30355 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 242841≤d) (hi : d<243097) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30355+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
