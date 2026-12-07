import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 13095533661123343, 3, 7316634200132986, 5808741478367012, 3, 11, 7, 3, 97, 5, 3, 43, 31, 3, 5, 47, 3, 239, 41, 3, 7, 10155931130065586, 3, 5767510687936475, 5, 3, 79, 7, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29587 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29587 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 236697≤d) (hi : d<236953) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29587+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
