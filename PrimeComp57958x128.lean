import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 29, 3, 13, 5, 3, 37, 7, 3, 5, 92089914666825225, 3, 73, 17, 3, 11, 13, 3, 449, 5, 3, 7, 60397791776478530, 3, 5, 18792398452268275, 3, 24143012279934906, 7, 3, 17, 50682760002413060, 3, 47, 5, 3, 19, 11, 3, 5, 69530577560135104, 3, 7, 37, 3, 87721346041385129, 613, 3, 11, 5, 3, 21754348343220157, 38291884620728565, 3, 5, 13, 3, 31735152522179327, 39428180850676598, 3, 59, 41, 3, 7, 5, 3, 33844542818735314, 23, 3, 5, 7, 3, 157, 99617683287189682, 3, 107, 22667457966015804, 3, 101, 5, 3, 11, 197, 3, 5, 73, 3, 233, 29, 3, 23, 7, 3, 19, 5, 3, 79, 109, 3, 5, 31, 3, 41, 11, 3, 7, 15196293663314830, 3, 44163044073286334, 5, 3, 71583397820501451, 7, 3, 5, 17, 3, 29, 17719373285364671, 3, 13, 229, 3, 131, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 57958 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp57958 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 463665≤d) (hi : d<464689) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<57958+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
