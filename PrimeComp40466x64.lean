import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 523, 3, 263, 569, 3, 41, 5, 3, 12067400566501173, 181, 3, 5, 17, 3, 61, 31, 3, 11, 163, 3, 7, 5, 3, 13, 227, 3, 5, 7, 3, 17, 127, 3, 281, 23, 3, 29, 5, 3, 251, 11, 3, 5, 19223769812797600, 3, 4812513131616937, 13566582175486196, 3, 475494415213928, 7, 3, 11, 5, 3, 17123430226550810, 179, 3, 5, 73, 3, 27900916085759152, 27998527487903239, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 40466 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp40466 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 323729≤d) (hi : d<324241) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<40466+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
