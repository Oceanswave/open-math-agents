import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 2330651172024700, 3, 31, 5, 3, 7, 11, 3, 5, 263, 3, 19, 7, 3, 2193756891030466, 7235050946096992, 3, 11, 5, 3, 13, 7648236818462088, 3, 5, 12645673573878954, 3, 7, 11221929078570658, 3, 1570041466934068, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29939 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29939 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 239513≤d) (hi : d<239769) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29939+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
