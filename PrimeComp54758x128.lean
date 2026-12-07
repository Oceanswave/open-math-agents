import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 17, 3, 307, 11, 3, 13, 19, 3, 7, 5, 3, 29, 14180422958963518, 3, 5, 7, 3, 17, 13, 3, 77502576644418716, 15068952418387045, 3, 53, 5, 3, 5501795330555467, 109, 3, 5, 2758973930468071, 3, 58317194398312370, 227, 3, 151, 7, 3, 56374075996462881, 5, 3, 2663619212176774, 63618272078865541, 3, 5, 31, 3, 11, 131, 3, 7, 17, 3, 251, 5, 3, 44260077135616810, 7, 3, 5, 113, 3, 39808879016522757, 19, 3, 107, 14034951776977942, 3, 17, 5, 3, 7, 67, 3, 5, 449, 3, 193, 7, 3, 11, 52895159021229531, 3, 13, 5, 3, 44389400755503745, 73848594948214415, 3, 5, 8485168649179920, 3, 7, 23, 3, 69059984786837530, 13, 3, 29, 5, 3, 19, 11, 3, 5, 59914053519062158, 3, 31, 16550161017527728, 3, 11216015229608800, 83009614932500137, 3, 7, 5, 3, 23, 76712500612260933, 3, 5, 7, 3, 13, 359, 3, 43, 46174087081306272]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54758 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54758 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 438065≤d) (hi : d<439089) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54758+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
