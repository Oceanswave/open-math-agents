import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 47, 207261953178354061, 3, 7, 11, 3, 17, 5, 3, 146408615667282633, 7, 3, 5, 279299799199915294, 3, 11, 238918365716074271, 3, 739, 227, 3, 29, 5, 3, 7, 109, 3, 5, 23, 3, 37, 7, 3, 174477388842753837, 180505350157773750, 3, 293, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 87460 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp87460 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 699681≤d) (hi : d<700001) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<87460+40
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
