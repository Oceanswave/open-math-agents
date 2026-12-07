import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [317, 3, 8589147490879812, 5, 3, 2204055931639777, 31, 3, 5, 4320026018050681, 3, 29, 11, 3, 6396757265506690, 6044985525738531, 3, 7, 5, 3, 23, 4582208369205021, 3, 5, 7, 3, 109, 43, 3, 13, 7953510943416925, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25875 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25875 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 207001≤d) (hi : d<207257) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25875+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
