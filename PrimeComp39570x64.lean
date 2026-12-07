import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 30310448836066921, 5, 3, 73, 37, 3, 5, 21712757974026895, 3, 15843793170447966, 11, 3, 7, 29052859322853272, 3, 139075239794040, 5, 3, 367, 7, 3, 5, 20660766971638376, 3, 3530732639155880, 17848507433848227, 3, 30305077890002596, 3591269560068037, 3, 22314435936817709, 5, 3, 7, 13, 3, 5, 71, 3, 41, 7, 3, 31, 11, 3, 5655604707970734, 5, 3, 21027859695316767, 563, 3, 5, 53, 3, 7, 61, 3, 17, 107, 3, 13, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39570 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39570 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 316561≤d) (hi : d<317073) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39570+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
