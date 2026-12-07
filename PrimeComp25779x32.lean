import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [94682637501430, 3, 7750767544506724, 239, 3, 5241759388864895, 6864426298410822, 3, 7, 5, 3, 19, 17, 3, 5, 7, 3, 3334707347653161, 47, 3, 11, 13, 3, 151, 5, 3, 59, 431, 3, 5, 19, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25779 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25779 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 206233≤d) (hi : d<206489) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25779+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
