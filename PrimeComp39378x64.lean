import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 47, 7, 3, 5, 11, 3, 487, 18884043010711034, 3, 139, 181, 3, 151, 5, 3, 7, 23, 3, 5, 9213065899857308, 3, 383, 7, 3, 43, 239, 3, 26383068617788833, 5, 3, 31274585705543424, 13, 3, 5, 14041056620722722, 3, 7, 11, 3, 23, 2879220154092757, 3, 8382683053439172, 5, 3, 17, 29835487576126009, 3, 5, 29, 3, 13381103631014295, 19, 3, 59, 30140132080695732, 3, 7, 5, 3, 28796796815756554, 4798557096751136]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39378 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39378 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 315025≤d) (hi : d<315537) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39378+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
