import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [61, 3, 5, 17, 3, 113, 4216183036965785, 3, 7, 7049262122244509, 3, 139, 5, 3, 193, 7, 3, 5, 107, 3, 17, 41844755898719, 3, 19, 3629910055421353, 3, 238326464520635, 5, 3, 7, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26451 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26451 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 211609≤d) (hi : d<211865) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26451+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
