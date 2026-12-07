import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 577, 5, 3, 47, 157, 3, 5, 11, 3, 643, 31, 3, 199, 7, 3, 64965779820370988, 5, 3, 11, 101, 3, 5, 2738671794561981, 3, 68767689847671726, 17, 3, 7, 29, 3, 19, 5, 3, 13, 7, 3, 5, 89, 3, 77821804996733323, 11, 3, 17, 67794276248295465, 3, 113, 5, 3, 7, 19, 3, 5, 211, 3, 53, 7, 3, 23, 41, 3, 29479537446857102, 5, 3, 71062249314703099, 59, 3, 5, 137, 3, 7, 139, 3, 13, 11, 3, 5884966394460934, 5, 3, 67, 69548907321847123, 3, 5, 10663267881368987, 3, 11, 13, 3, 19, 127, 3, 7, 5, 3, 17, 46634967858162782, 3, 5, 7, 3, 41, 401, 3, 103, 23, 3, 163, 5, 3, 81716531033487338, 25265760692188328, 3, 5, 61, 3, 18328918763167285, 29, 3, 11, 7, 3, 101, 5, 3, 59, 13, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54886 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54886 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 439089≤d) (hi : d<440113) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54886+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
