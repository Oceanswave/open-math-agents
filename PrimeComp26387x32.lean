import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4933301275485349, 5, 3, 61, 3472221912814601, 3, 5, 5067453803363034, 3, 7, 5973411558225589, 3, 9048477400673152, 127, 3, 3316612774371995, 5, 3, 8283525853157834, 151, 3, 5, 41, 3, 13, 6212543210782032, 3, 7872301132721737, 11, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26387 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26387 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 211097≤d) (hi : d<211353) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26387+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
