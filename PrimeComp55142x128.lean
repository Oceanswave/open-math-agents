import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [43, 5, 3, 7, 80304768835324928, 3, 5, 47291645945620292, 3, 23, 7, 3, 13, 163, 3, 64988116227345890, 5, 3, 79609043641792088, 607, 3, 5, 19, 3, 7, 13, 3, 11, 19455413124679239, 3, 47, 5, 3, 191, 29, 3, 5, 239, 3, 13802457681751554, 61, 3, 17, 43, 3, 7, 5, 3, 37, 11, 3, 5, 7, 3, 69305240824883130, 23, 3, 179, 131, 3, 11, 5, 3, 29, 13, 3, 5, 101, 3, 79, 60952435791175314, 3, 17658419869410092, 7, 3, 7391485093730689, 5, 3, 23, 19, 3, 5, 11, 3, 83, 37, 3, 7, 62846098935312648, 3, 13, 5, 3, 11, 7, 3, 5, 10226570250180312, 3, 359, 38922635114671260, 3, 46626384945100888, 13, 3, 151, 5, 3, 7, 19375949285326225, 3, 5, 31908580855390962, 3, 167, 7, 3, 19, 653, 3, 23834877086493409, 5, 3, 68347824637177498, 23, 3, 5, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 55142 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp55142 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 441137≤d) (hi : d<442161) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<55142+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
