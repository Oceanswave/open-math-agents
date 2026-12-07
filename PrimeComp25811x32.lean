import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4039679176693602, 37, 3, 97, 7, 3, 241, 5, 3, 67, 11, 3, 5, 4490560625176508, 3, 13, 107, 3, 7, 4064479311584733, 3, 11, 5, 3, 41, 7, 3, 5, 13, 3, 61, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25811 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25811 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 206489≤d) (hi : d<206745) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25811+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
