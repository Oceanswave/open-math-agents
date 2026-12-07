import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 50529884330574241, 5, 3, 53, 7, 3, 5, 17, 3, 491, 197, 3, 463, 20072927542850565, 3, 11, 5, 3, 7, 41, 3, 5, 43, 3, 13, 7, 3, 17678722331771208, 29, 3, 61, 5, 3, 509, 571, 3, 5, 11, 3, 7, 503, 3, 67, 25161472010089119, 3, 28813622615580809, 5, 3, 11, 69495234136363529, 3, 5, 55118691076982357, 3, 8066220357177234, 25693324118536601, 3, 29, 17, 3, 7, 5, 3, 13, 42632632421903957, 3, 5, 7, 3, 5319121472235877, 11, 3, 181, 37, 3, 17, 5, 3, 57578938690807738, 107, 3, 5, 65854053806694179, 3, 63378456114395083, 55266142498018346, 3, 7034404536403603, 7, 3, 367, 5, 3, 23, 383, 3, 5, 241, 3, 271, 409, 3, 7, 11, 3, 13478929289111737, 5, 3, 31, 7, 3, 5, 109, 3, 11, 13, 3, 211, 263, 3, 15911870098713549, 5, 3, 7, 23124365840488258, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52710 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52710 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 421681≤d) (hi : d<422705) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52710+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
