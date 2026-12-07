import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 55834563247092763, 3, 5, 17, 3, 487, 7, 3, 60926695601429990, 56721316434293990, 3, 41, 5, 3, 19, 37, 3, 5, 19378257372989423, 3, 7, 57423663081544629, 3, 11, 54110990900749028, 3, 3828795487599236, 5, 3, 32989765951783718, 131, 3, 5, 19, 3, 79, 67, 3, 31, 62118301837540136, 3, 7, 5, 3, 24835663383521016, 11, 3, 5, 7, 3, 97, 50552304546257953, 3, 47, 17, 3, 11, 5, 3, 22476266208763498, 181, 3, 5, 14018649815344294, 3, 53069712277110851, 64341779988108762, 3, 251, 7, 3, 13, 5, 3, 523, 59, 3, 5, 11, 3, 44786727961322707, 55153253177502810, 3, 7, 13, 3, 331, 5, 3, 11, 7, 3, 5, 41, 3, 127, 167, 3, 65933289869151059, 3153212137301730, 3, 73502560416468019, 5, 3, 7, 17, 3, 5, 62192955404844548, 3, 13, 7, 3, 69349058469016363, 79, 3, 56303777974283243, 5, 3, 43, 227, 3, 5, 13, 3, 7, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53990 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53990 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 431921≤d) (hi : d<432945) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53990+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
