import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19724772400742387, 3, 14171331915862066, 5, 3, 23, 25701081461901733, 3, 5, 29544098124799076, 3, 7, 37, 3, 11, 383, 3, 181, 5, 3, 29096681631311244, 19727056149247811, 3, 5, 29, 3, 419, 6825539527177456, 3, 13, 25724426875072480, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 19, 13, 3, 61, 73, 3, 11, 5, 3, 43, 23, 3, 5, 337, 3, 34823498883635, 38837105848106377, 3, 30184644777427955, 7, 3, 239, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42450 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42450 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 339601≤d) (hi : d<340113) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42450+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
