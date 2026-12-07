import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 7, 3, 8367017764718895, 41, 3, 21836630693049673, 11, 3, 10739047975608152, 5, 3, 439, 83, 3, 5, 17, 3, 11, 11055281188335895, 3, 491, 7, 3, 71, 5, 3, 19, 337, 3, 5, 47, 3, 13, 313, 3, 7, 131, 3, 11563529709140390, 5, 3, 8784911376979944, 7, 3, 5, 13, 3, 97, 19813227305799386, 3, 11, 33351790419540, 3, 27008799786640229, 5, 3, 7, 251, 3, 5, 16742589505515783, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39442 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39442 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 315537≤d) (hi : d<316049) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39442+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
