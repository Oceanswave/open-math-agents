import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 13, 40830235514537213, 3, 5, 7, 3, 61, 10091537935120441, 3, 239, 71, 3, 19, 5, 3, 33087504629228166, 11227319116350987, 3, 5, 37, 3, 31, 15853390232665393, 3, 32092136983326112, 7, 3, 103, 5, 3, 17, 19, 3, 5, 293, 3, 11, 29, 3, 7, 23, 3, 21453838774697390, 5, 3, 89, 7, 3, 5, 59, 3, 35978398287765191, 13, 3, 43, 20353024329499875, 3, 33555752636935711, 5, 3, 7, 47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43218 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43218 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 345745≤d) (hi : d<346257) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43218+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
