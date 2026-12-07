import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 5, 3, 53, 7, 3, 5, 12694779881931690, 3, 197, 379, 3, 19, 251, 3, 13, 5, 3, 7, 6790702099097967, 3, 5, 11, 3, 4373381145852828, 7, 3, 109, 13, 3, 9194545396927097]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30451 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30451 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 243609≤d) (hi : d<243865) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30451+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
