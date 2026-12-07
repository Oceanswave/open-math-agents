import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 5, 3, 11, 7839512923969641, 3, 5, 5107693545597600, 3, 9661220682301494, 9462235252027700, 3, 10224433822874003, 13, 3, 7, 5, 3, 29, 37, 3, 5, 7, 3, 438081693790235, 11, 3, 2437303234649632, 6199881944321626, 3, 1259913631794414, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27347 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27347 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 218777≤d) (hi : d<219033) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27347+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
