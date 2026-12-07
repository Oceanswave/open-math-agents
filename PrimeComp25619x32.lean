import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 97, 3, 71, 5, 3, 29, 7, 3, 5, 738406209803547, 3, 13, 53, 3, 11, 2923574256222115, 3, 6552535067194649, 5, 3, 7, 3103266170753812, 3, 5, 13, 3, 199, 7, 3, 449, 6013722511984702]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25619 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25619 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 204953≤d) (hi : d<205209) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25619+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
