import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 257, 281, 3, 23, 1277077340150651, 3, 107, 5, 3, 4043176095888797, 11, 3, 5, 10197627733262085, 3, 13, 479, 3, 6358473304880875, 7, 3, 11, 5, 3, 401, 17, 3, 5, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30099 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30099 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 240793≤d) (hi : d<241049) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30099+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
