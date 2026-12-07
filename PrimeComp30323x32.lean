import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 13, 3, 37, 10096438576344856, 3, 4408379281432873, 7, 3, 151, 5, 3, 6318378522681307, 6849469178989938, 3, 5, 3892157998392253, 3, 13402981312777364, 11, 3, 7, 31, 3, 17, 5, 3, 13, 7, 3, 5, 139]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30323 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30323 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 242585≤d) (hi : d<242841) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30323+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
