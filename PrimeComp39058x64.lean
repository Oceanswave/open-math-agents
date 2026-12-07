import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 13, 3, 137, 5, 3, 11, 7, 3, 5, 11440945098661346, 3, 19, 241, 3, 23, 25498197755368112, 3, 13503561524806518, 5, 3, 7, 29, 3, 5, 7991178563975045, 3, 13, 7, 3, 179, 19, 3, 13084389792860425, 5, 3, 37, 257, 3, 5, 13, 3, 7, 17, 3, 307, 11896623458873236, 3, 955424558807901, 5, 3, 29, 139, 3, 5, 211, 3, 14564915464522625, 27298914040446996, 3, 17, 11, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39058 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39058 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 312465≤d) (hi : d<312977) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39058+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
