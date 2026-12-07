import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5163863351515152, 5, 3, 6066702410181662, 11, 3, 5, 19, 3, 7, 349, 3, 13, 17, 3, 11, 5, 3, 167, 191, 3, 5, 21270758750822686, 3, 5080794156797817, 13, 3, 13810470367803741, 18863258171718749, 3, 7, 5, 3, 4816196065099989, 17462213115803796, 3, 5, 7, 3, 229, 251, 3, 2625648321806809, 37, 3, 19, 5, 3, 11, 59, 3, 5, 29, 3, 15707130984713889, 23, 3, 347, 7, 3, 307, 5, 3, 47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37202 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37202 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 297617≤d) (hi : d<298129) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37202+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
