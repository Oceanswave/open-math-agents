import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 3594933756307775, 3, 5, 7, 3, 904619924772614, 17, 3, 31, 157, 3, 73, 5, 3, 67, 13, 3, 5, 19, 3, 4703122284986787, 3576646854522298, 3, 11, 7, 3, 6580259802409557, 5, 3, 23, 41]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23795 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23795 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 190361≤d) (hi : d<190617) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23795+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
