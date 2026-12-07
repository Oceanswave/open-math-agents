import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 101, 11, 3, 71, 7, 3, 59, 5, 3, 89, 19, 3, 5, 7787590762525620, 3, 8589511815809225, 19544272669983570, 3, 7, 3336867086087271, 3, 17, 5, 3, 43, 7, 3, 5, 30912487789131483, 3, 13, 19492960488252030, 3, 29, 11, 3, 67, 5, 3, 7, 14047673021737732, 3, 5, 13, 3, 11, 7, 3, 19, 9924116056465127, 3, 229, 5, 3, 9705412374282474, 17, 3, 5, 107, 3, 7, 18620115712556053, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39250 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39250 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 314001≤d) (hi : d<314513) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39250+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
