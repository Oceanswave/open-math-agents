import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 457, 23, 3, 5, 7, 3, 47, 3566303037399655, 3, 11, 307, 3, 12511974884259250, 5, 3, 29, 11258521276684178, 3, 5, 263, 3, 13250504711663902, 3553222089556224, 3, 13, 7, 3, 1456539965719435, 5, 3, 19114179700802066, 11, 3, 5, 10313112757530592, 3, 10545072918253740, 13, 3, 7, 37, 3, 11, 5, 3, 89, 7, 3, 5, 3372902968470647, 3, 5931752534075821, 67, 3, 71, 521, 3, 353, 5, 3, 7, 18064220331670668, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33874 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33874 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 270993≤d) (hi : d<271505) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33874+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
