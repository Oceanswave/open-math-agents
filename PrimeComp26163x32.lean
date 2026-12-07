import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 353, 3, 5, 4717512143075069, 3, 23, 7, 3, 3996368856189825, 6438295232562973, 3, 13, 5, 3, 2321243532212569, 4456992056374843, 3, 5, 11, 3, 7, 5773444483130486, 3, 19, 13, 3, 317, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26163 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26163 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 209305≤d) (hi : d<209561) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26163+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
