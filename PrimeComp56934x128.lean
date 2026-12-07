import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [18832457283299531, 3, 46982951679979783, 7, 3, 3455577792572133, 11, 3, 1984439079912511, 5, 3, 23, 103, 3, 5, 73, 3, 7, 17, 3, 41, 53, 3, 59, 5, 3, 24473462176999876, 13, 3, 5, 107, 3, 37, 22236504291370362, 3, 17, 85942192013728542, 3, 7, 5, 3, 67, 42101945718843556, 3, 5, 7, 3, 27907677063696102, 607, 3, 11, 22756489055165026, 3, 13, 5, 3, 94594521789477891, 23, 3, 5, 28309772083670148, 3, 17556397656751299, 50743263201616791, 3, 82040604077863949, 7, 3, 593, 5, 3, 31, 11, 3, 5, 137, 3, 149, 61, 3, 7, 439, 3, 11, 5, 3, 17, 7, 3, 5, 69481277118575989, 3, 13, 101, 3, 20941357995248422, 66331008849339645, 3, 29, 5, 3, 7, 31, 3, 5, 11, 3, 59163588264616920, 7, 3, 25169866425014332, 19, 3, 14189942512843570, 5, 3, 11, 87893717511893211, 3, 5, 17, 3, 7, 73839550351655823, 3, 151, 23, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56934 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56934 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 455473≤d) (hi : d<456497) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56934+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
