import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 89, 5, 3, 67, 31, 3, 5, 13, 3, 11, 17159350936652496, 3, 7, 467, 3, 8396415966010997, 5, 3, 439, 7, 3, 5, 181, 3, 15095320902320498, 19, 3, 37, 17, 3, 233, 5, 3, 7, 14897790335834922, 3, 5, 107, 3, 13175936865206863, 7, 3, 11, 97, 3, 17, 5, 3, 17482449585841134, 16193349410697117, 3, 5, 29, 3, 7, 4810207607666859, 3, 2042165350662925, 23, 3, 281, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32850 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32850 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 262801≤d) (hi : d<263313) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32850+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
