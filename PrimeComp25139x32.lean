import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 1886613791308568, 3, 197, 5, 3, 17, 37, 3, 5, 1022704981578144, 3, 3167765929605153, 311, 3, 2426069185740084, 53, 3, 7, 5, 3, 6253175789957729, 11, 3, 5, 7, 3, 2464082862270161, 4629266137028854, 3, 271, 61]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25139 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25139 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 201113≤d) (hi : d<201369) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25139+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
