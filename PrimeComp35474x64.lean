import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13824333363815416, 7, 3, 17310264358701829, 5, 3, 19, 17, 3, 5, 15548969904785809, 3, 23, 73, 3, 7, 11, 3, 15739111135246380, 5, 3, 694715298351194, 7, 3, 5, 19, 3, 11, 191, 3, 439, 16766840329798241, 3, 5296269879231513, 5, 3, 7, 13, 3, 5, 29, 3, 10588633524310593, 7, 3, 14578157177825260, 5753379891495784, 3, 31, 5, 3, 18785201144591042, 47, 3, 5, 11734090318056893, 3, 7, 17, 3, 11, 67, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 35474 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp35474 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 283793≤d) (hi : d<284305) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<35474+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
