import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 199, 23, 3, 13, 663495994823222, 3, 11, 5, 3, 19, 29, 3, 5, 5348639133228619, 3, 101, 13, 3, 419, 7, 3, 9564752305113292, 5, 3, 23, 7951342793706611, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28627 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28627 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 229017≤d) (hi : d<229273) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28627+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
