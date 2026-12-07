import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7161977007485808, 11, 3, 23, 5, 3, 17568036636480281, 7921267966276092, 3, 5, 13, 3, 11, 19, 3, 2308460874816061, 7, 3, 13606852748150753, 5, 3, 373, 6031226277749042, 3, 5, 17, 3, 73, 29, 3, 7, 103, 3, 13574031000214945, 5, 3, 13, 7, 3, 5, 283, 3, 17, 26121159575508572, 3, 11, 1045361628481590, 3, 61, 5, 3, 7, 113, 3, 5, 149, 3, 29, 7, 3, 79, 10915921796073977, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37138 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37138 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 297105≤d) (hi : d<297617) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37138+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
