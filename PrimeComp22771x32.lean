import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 6044872714358393, 5, 3, 3690743497668632, 256359782999504, 3, 5, 5578745571691095, 3, 31, 17, 3, 7, 11, 3, 5125910285792941, 5, 3, 23, 7, 3, 5, 1641192251327954, 3, 11, 13, 3, 17, 179, 3, 3066683398849330]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 22771 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp22771 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 182169≤d) (hi : d<182425) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<22771+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
