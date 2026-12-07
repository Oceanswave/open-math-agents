import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 13, 3, 11, 70263534371010124, 3, 631, 43266295961647599, 3, 397, 5, 3, 7, 55579752243876758, 3, 5, 9330112357703727, 3, 263, 7, 3, 76039645542400822, 277, 3, 19, 5, 3, 13, 48489912718629454, 3, 5, 83, 3, 7, 197, 3, 11, 17, 3, 71, 5, 3, 46989663604423545, 19, 3, 5, 35339491614074975, 3, 81058126883877585, 23, 3, 81993769029844366, 47, 3, 7, 5, 3, 10024600753932259, 11, 3, 5, 7, 3, 113, 89, 3, 13, 81210799995088111, 3, 11, 5, 3, 23, 65540132781827385, 3, 5, 367, 3, 41, 13, 3, 19, 7, 3, 11602224480293537, 5, 3, 29, 17, 3, 5, 11, 3, 39456529471598632, 617, 3, 7, 84192487236087302, 3, 47, 5, 3, 11, 7, 3, 5, 53, 3, 20032171722990018, 83608587620053949, 3, 12627022448892047, 31, 3, 83, 5, 3, 7, 13, 3, 5, 54155582097617086, 3, 6528936711911932, 7, 3, 51276582997617440, 77013622251819159]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 58598 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp58598 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 468785≤d) (hi : d<469809) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<58598+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
