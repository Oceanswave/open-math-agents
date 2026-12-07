import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 23, 307, 3, 353, 235813454102765, 3, 7, 5, 3, 11, 4809532331222659, 3, 5, 7, 3, 19, 31, 3, 79, 8624009041481058, 3, 2687652261304942, 5, 3, 241, 13, 3, 5, 9063453446513917, 3, 3701459493869125]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26515 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26515 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 212121≤d) (hi : d<212377) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26515+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
