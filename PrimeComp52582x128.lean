import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 11, 3, 97, 47, 3, 449, 7, 3, 12673241243693211, 5, 3, 11, 60321235424854688, 3, 5, 19, 3, 41565544860630332, 71, 3, 7, 43, 3, 59767367351637871, 5, 3, 89, 7, 3, 5, 337, 3, 37206711190296054, 11, 3, 13, 61, 3, 4266762330893919, 5, 3, 7, 53173406424997513, 3, 5, 38062661318031554, 3, 72122962258804720, 7, 3, 17, 64223039739907007, 3, 19, 5, 3, 15212353935978650, 353, 3, 5, 23, 3, 7, 22929463973025007, 3, 41, 11, 3, 397, 5, 3, 25920843034439210, 19, 3, 5, 13992016278775312, 3, 11, 53, 3, 59789162264334241, 31, 3, 7, 5, 3, 55696005254162490, 13, 3, 5, 7, 3, 18581301253029581, 24879785984467668, 3, 47506559498582060, 151, 3, 29, 5, 3, 17, 521, 3, 5, 127, 3, 43, 191, 3, 11, 7, 3, 13, 5, 3, 173, 6609003783512888, 3, 5, 23175850187364633, 3, 557, 3480756012455916, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52582 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52582 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 420657≤d) (hi : d<421681) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52582+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
