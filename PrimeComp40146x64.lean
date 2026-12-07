import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4535517750877166, 3, 5, 31017845800640069, 3, 7, 13, 3, 11, 23, 3, 103, 5, 3, 101, 5634192109722134, 3, 5, 19215500735533824, 3, 11983180638395901, 383, 3, 211, 97, 3, 7, 5, 3, 331, 11, 3, 5, 7, 3, 20531852527821283, 521, 3, 563, 41, 3, 11, 5, 3, 17, 13, 3, 5, 17497764760566088, 3, 19357254971625445, 11352220470630780, 3, 23555663229435648, 7, 3, 32755953735725277, 5, 3, 37, 263, 3, 5, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40146 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40146 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 321169≤d) (hi : d<321681) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40146+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
