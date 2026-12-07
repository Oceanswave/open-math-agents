import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [67, 3, 10234167048006140, 7, 3, 7228964362864278, 5, 3, 89, 12189446213758247, 3, 5, 37, 3, 13, 17, 3, 7, 53, 3, 7235239083316171, 5, 3, 6461284869579963, 7, 3, 5, 13, 3, 6812939472188872, 139, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29907 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29907 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 239257≤d) (hi : d<239513) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29907+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
