import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [10515499584685008, 624946957550617, 3, 131, 7822445010891590, 3, 37, 5, 3, 61, 593311872393295, 3, 5, 43, 3, 11500549733734314, 241, 3, 53, 7, 3, 67, 5, 3, 29, 8572843369112532, 3, 5, 17, 3, 11, 101]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28211 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28211 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 225689≤d) (hi : d<225945) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28211+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
