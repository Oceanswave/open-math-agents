import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [179, 3, 67, 5, 3, 7, 29, 3, 5, 271, 3, 92003388377172958, 7, 3, 59811352552570805, 11, 3, 37, 5, 3, 189912882354181, 71031435474812281, 3, 5, 443, 3, 7, 68828514587914850, 3, 13, 17, 3, 55944788834794971, 5, 3, 29, 58034624077174207, 3, 5, 52086260519555776, 3, 43, 13, 3, 137, 28068533697208959, 3, 7, 5, 3, 131, 23, 3, 5, 7, 3, 19, 26622039002835760, 3, 11, 281, 3, 563, 5, 3, 83, 66404127304054002, 3, 5, 67, 3, 101, 57089423300123398, 3, 23, 7, 3, 227, 5, 3, 70507168088361488, 11, 3, 5, 43, 3, 106146795460138705, 31, 3, 7, 41, 3, 11, 5, 3, 173, 7, 3, 5, 61, 3, 76773388384712048, 107876817902204470, 3, 101658158404482088, 107, 3, 13, 5, 3, 7, 521, 3, 5, 11, 3, 53, 7, 3, 367, 13, 3, 29, 5, 3, 11, 86875704708205733, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60390 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60390 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 483121≤d) (hi : d<484145) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60390+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
