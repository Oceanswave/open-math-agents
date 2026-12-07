import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 13562697220246464, 13, 3, 5, 23, 3, 193, 37, 3, 43, 7, 3, 10265061900931438, 5, 3, 19, 173, 3, 5, 41, 3, 11, 26221110609704103, 3, 7, 16034058382994852, 3, 13, 5, 3, 107, 7, 3, 5, 19, 3, 26769175293805973, 1936144862100821, 3, 8277787218399760, 13, 3, 13319035342156901, 5, 3, 7, 31, 3, 5, 18230790667200974, 3, 12786930232443609, 7, 3, 11, 29, 3, 24022740482520349, 5, 3, 41, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37458 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37458 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 299665≤d) (hi : d<300177) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37458+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
