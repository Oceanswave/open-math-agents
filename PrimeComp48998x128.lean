import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 7, 3, 83, 67, 3, 7071281736212517, 13, 3, 31, 5, 3, 23, 37, 3, 5, 47730665692240452, 3, 317, 271, 3, 30534815208831049, 7, 3, 52949777340289513, 5, 3, 31220954285528466, 16096544593908575, 3, 5, 52773868965767914, 3, 11, 223, 3, 7, 55133421662009485, 3, 32936143314378074, 5, 3, 933475545457995, 7, 3, 5, 13, 3, 19, 17, 3, 79, 89, 3, 71, 5, 3, 7, 23, 3, 5, 6982925207561199, 3, 34438576689120675, 7, 3, 11, 19, 3, 173, 5, 3, 13, 2784769857093903, 3, 5, 14036916587562304, 3, 7, 167, 3, 23, 431, 3, 41, 5, 3, 37, 11, 3, 5, 499, 3, 607, 28159610121400159, 3, 97, 13939085809846472, 3, 7, 5, 3, 31, 24687808183766661, 3, 5, 7, 3, 43790973722106454, 10765267139512563, 3, 13, 59, 3, 331, 5, 3, 17, 36416387250908752, 3, 5, 11, 3, 42736671877977865, 13, 3, 163, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48998 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48998 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 391985≤d) (hi : d<393009) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48998+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
