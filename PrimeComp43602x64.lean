import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 32869833007652963, 23, 3, 17, 5, 3, 13, 18696129811119453, 3, 5, 383, 3, 7, 30182146952203548, 3, 11, 151, 3, 461, 5, 3, 263, 421, 3, 5, 41, 3, 19, 113, 3, 29, 736942835414659, 3, 7, 5, 3, 27216483292420489, 11, 3, 5, 7, 3, 37, 6003139332261002, 3, 13, 19, 3, 11, 5, 3, 5739858691491949, 71, 3, 5, 103, 3, 43, 13, 3, 21224899732153400, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43602 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43602 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 348817≤d) (hi : d<349329) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43602+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
