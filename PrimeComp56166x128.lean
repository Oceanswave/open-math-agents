import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [613, 3, 5, 2317284647430424, 3, 19, 571, 3, 7, 41, 3, 26344385004047830, 5, 3, 23745186162532789, 7, 3, 5, 62927126157103398, 3, 23, 17, 3, 37, 19, 3, 11, 5, 3, 7, 77883845974472488, 3, 5, 31, 3, 35153398278985574, 7, 3, 17, 211, 3, 13, 5, 3, 54687727807693113, 35009172658359412, 3, 5, 11, 3, 7, 43, 3, 61, 13, 3, 83, 5, 3, 11, 37, 3, 5, 82698149832166848, 3, 599, 23, 3, 379, 281, 3, 7, 5, 3, 43345070620553137, 60538661061904137, 3, 5, 7, 3, 13, 11, 3, 29, 6205506132654926, 3, 311, 5, 3, 17, 421, 3, 5, 13, 3, 31, 659, 3, 35413419405584260, 7, 3, 33464988258426643, 5, 3, 44013541830716790, 51070663478187716, 3, 5, 38413811523236591, 3, 85097968637616960, 31978285171327517, 3, 7, 11, 3, 39699241228927353, 5, 3, 13, 7, 3, 5, 17, 3, 11, 31, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56166 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56166 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 449329≤d) (hi : d<450353) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56166+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
