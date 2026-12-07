import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 13, 5, 3, 17, 1923522085348587, 3, 5, 7692652685417456, 3, 5171292601105530, 439, 3, 7, 13, 3, 23, 5, 3, 7490291300631874, 7, 3, 5, 2703884909298939, 3, 47, 29, 3, 5215621987333011, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25395 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25395 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 203161≤d) (hi : d<203417) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25395+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
