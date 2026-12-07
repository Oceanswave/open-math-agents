import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 109, 3, 5, 197, 3, 6945543685533294, 7, 3, 103, 4383838829327459, 3, 13, 5, 3, 1363494187676953, 11, 3, 5, 17, 3, 7, 1546379198596945, 3, 12983125429591524, 13, 3, 11, 5, 3, 443]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30259 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30259 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 242073≤d) (hi : d<242329) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30259+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
