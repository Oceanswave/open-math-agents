import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 20865993800025442, 31, 3, 7, 5, 3, 47, 37, 3, 5, 7, 3, 4831118715017414, 211, 3, 29648727124510107, 11, 3, 24735792176592470, 5, 3, 313, 13, 3, 5, 27019064006021604, 3, 11, 17, 3, 30545370038340574, 7, 3, 41, 5, 3, 33441736575405986, 28911417678866859, 3, 5, 269, 3, 3192457429345774, 83, 3, 7, 36689294954534566, 3, 13, 5, 3, 27278687827892519, 7, 3, 5, 113, 3, 4974571991626062, 401, 3, 11, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42898 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42898 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 343185≤d) (hi : d<343697) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42898+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
