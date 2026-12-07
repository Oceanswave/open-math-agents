import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23427211816018365, 3, 5, 7, 3, 41, 12560778940423663, 3, 21199904136615496, 463, 3, 17, 5, 3, 227, 31111905074735328, 3, 5, 197, 3, 9807710850695196, 23, 3, 13, 7, 3, 19, 5, 3, 15037206458564747, 36488929025539682, 3, 5, 635079970475138, 3, 11, 13, 3, 7, 181, 3, 34855892793462328, 5, 3, 23, 7, 3, 5, 103, 3, 26588166843117537, 347, 3, 223, 10896336473940700, 3, 29380140455703962, 5, 3, 7, 29, 3, 5, 37]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42066 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42066 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 336529≤d) (hi : d<337041) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42066+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
