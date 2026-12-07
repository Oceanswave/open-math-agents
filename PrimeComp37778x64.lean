import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 19, 3, 479, 47, 3, 10127647276806369, 7, 3, 11896719635536909, 5, 3, 149, 26892818282046360, 3, 5, 191, 3, 83, 61, 3, 7, 11, 3, 13514695406602122, 5, 3, 29, 7, 3, 5, 23, 3, 11, 13, 3, 18043912155722678, 353, 3, 19, 5, 3, 7, 443, 3, 5, 13451852771649602, 3, 18444626081739009, 7, 3, 47, 127, 3, 23, 5, 3, 14061063022093464, 19, 3, 5, 263, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37778 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37778 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 302225≤d) (hi : d<302737) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37778+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
