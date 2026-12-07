import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 13, 5, 3, 17, 11, 3, 5, 2594119368149315, 3, 7, 21724648472532815, 3, 39715613259404672, 13, 3, 11, 5, 3, 293, 370084959235346, 3, 5, 45329498845378194, 3, 37, 89, 3, 157, 13206318827595915, 3, 7, 5, 3, 32743016020161654, 45369109521459284, 3, 5, 7, 3, 13, 113, 3, 37341507167861088, 23, 3, 14342410535099330, 5, 3, 11, 79, 3, 5, 13, 3, 17, 73, 3, 39026387284664635, 7, 3, 199, 5, 3, 35350091403053758, 41, 3, 5, 179, 3, 491, 11, 3, 7, 19, 3, 16920709002910549, 5, 3, 13, 7, 3, 5, 45508298378094836, 3, 37204898270348019, 28645296351043262, 3, 29, 17, 3, 33646450131796292, 5, 3, 7, 43, 3, 5, 67, 3, 283, 7, 3, 149, 11, 3, 17, 5, 3, 43835215384997112, 47, 3, 5, 23, 3, 7, 2346386399824514, 3, 13, 449, 3, 3136931379995176, 5, 3, 103, 31, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45286 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 362289≤d) (hi : d<363313) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45286+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
