import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 23, 3, 4760876291381483, 11, 3, 367, 8393501454587949, 3, 163, 5, 3, 7, 19, 3, 5, 3765492864995062, 3, 107, 7, 3, 17, 227, 3, 13, 5, 3, 73, 71, 3, 5, 199, 3, 7, 79, 3, 8672394516265842, 11, 3, 9793380557991255, 5, 3, 29, 5945489578608085, 3, 5, 349, 3, 11, 37, 3, 19, 89, 3, 7, 5, 3, 47, 13145773772838229, 3, 5, 7, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32978 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32978 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 263825≤d) (hi : d<264337) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32978+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
