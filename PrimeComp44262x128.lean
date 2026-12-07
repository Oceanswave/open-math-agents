import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17095886930338125, 3, 31, 33669162841638249, 3, 7, 5, 3, 17, 23297736013825958, 3, 5, 7, 3, 18451014880100651, 19, 3, 11, 179, 3, 14267027996553884, 5, 3, 41, 13, 3, 5, 5471391558158729, 3, 4114510726619503, 33316172080064954, 3, 17474848298442958, 7, 3, 36495002880434793, 5, 3, 19812258645831074, 11, 3, 5, 17, 3, 43, 127, 3, 7, 113, 3, 11, 5, 3, 19, 7, 3, 5, 38709320414951560, 3, 17, 109, 3, 61, 13, 3, 131, 5, 3, 7, 59, 3, 5, 11, 3, 41299373485810827, 7, 3, 431, 229, 3, 27688369186172631, 5, 3, 11, 149, 3, 5, 37, 3, 7, 199, 3, 43516413705764771, 17, 3, 31, 5, 3, 38536018417009006, 367, 3, 5, 13, 3, 71, 11, 3, 23783284449002589, 4542416920796592, 3, 7, 5, 3, 151, 19099526106509610, 3, 5, 7, 3, 8909913511132162, 31004206354694385, 3, 14777972389125696, 61, 3, 23, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44262 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44262 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 354097≤d) (hi : d<355121) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44262+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
