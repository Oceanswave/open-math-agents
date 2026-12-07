import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [179, 3, 5, 13, 3, 47, 7, 3, 239, 606669923499315, 3, 41, 5, 3, 14491583036527021, 43, 3, 5, 31, 3, 7, 11, 3, 17, 61, 3, 6421387518876971, 5, 3, 13, 23, 3, 5, 14532749607632574, 3, 3435206259979808, 16977245487918647, 3, 457, 443, 3, 7, 5, 3, 11499124946743077, 4085612233014359, 3, 5, 7, 3, 19, 10625859216020749, 3, 23, 11, 3, 53, 5, 3, 17035059491645405, 4450725071361863, 3, 5, 433]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32466 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32466 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 259729≤d) (hi : d<260241) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32466+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
