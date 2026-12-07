import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [83, 3, 11, 2394278516985740, 3, 243041223703371, 19, 3, 17, 5, 3, 7, 8394945920810685, 3, 5, 2439895575650294, 3, 6141681981353891, 7, 3, 5711765959652001, 3449286227260030, 3, 6709139201382823, 5, 3, 439, 23, 3, 5, 43, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26259 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26259 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 210073≤d) (hi : d<210329) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26259+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
