import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 101, 2175185055928027, 3, 29, 5, 3, 1809851730217505, 179, 3, 5, 17, 3, 7415604005034892, 229, 3, 4234798136714248, 347, 3, 7, 5, 3, 821947896587598, 263, 3, 5, 7, 3, 17, 3251203052402802, 3, 47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 24403 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp24403 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 195225≤d) (hi : d<195481) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<24403+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
