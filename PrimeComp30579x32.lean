import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [12160732486449050, 3, 349, 7, 3, 11, 17, 3, 23, 5, 3, 13020450310479142, 41, 3, 5, 13617228278545431, 3, 7, 13, 3, 61, 229, 3, 17, 5, 3, 14528844202237924, 11, 3, 5, 12115067201198977, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30579 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30579 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 244633≤d) (hi : d<244889) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30579+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
