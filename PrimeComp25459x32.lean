import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 353, 347, 3, 5, 2975732828136561, 3, 41, 19, 3, 11, 1439125288901066, 3, 7, 5, 3, 13, 3820081889622602, 3, 5, 7, 3, 23, 6487887534231385, 3, 4295261139562498, 17, 3, 1368519366234658, 5, 3, 6888216159452331]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25459 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25459 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 203673≤d) (hi : d<203929) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25459+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
