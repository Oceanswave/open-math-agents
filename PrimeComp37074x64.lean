import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [11, 3, 19, 47, 3, 17, 29, 3, 43, 5, 3, 7, 227, 3, 5, 16577110616377204, 3, 18149421508971434, 7, 3, 11160322022213964, 19, 3, 13, 5, 3, 17069694677131915, 293, 3, 5, 8942547312210821, 3, 7, 11, 3, 29, 13, 3, 337, 5, 3, 17301368003857723, 4123843829375995, 3, 5, 23, 3, 3816952855590122, 131, 3, 47, 43, 3, 7, 5, 3, 17, 7334837944919561, 3, 5, 7, 3, 13, 24413474909921152]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37074 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37074 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 296593≤d) (hi : d<297105) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37074+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
