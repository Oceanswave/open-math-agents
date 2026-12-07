import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [1546723759428874, 89, 3, 5, 7, 3, 151, 29, 3, 2002195245282463, 13, 3, 3902920690654427, 5, 3, 8401736577031132, 6284083106418586, 3, 5, 11, 3, 7104507498835979, 19, 3, 103, 7, 3, 9657906436467627, 5, 3, 11, 2350359072710778]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27155 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27155 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 217241≤d) (hi : d<217497) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27155+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
