import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [79, 3, 5, 13592581833504657, 3, 34013536185522629, 32555658843100244, 3, 11, 7, 3, 53, 5, 3, 13, 137, 3, 5, 277, 3, 92422137707322605, 19, 3, 7, 17, 3, 79874293714219984, 5, 3, 89, 7, 3, 5, 23, 3, 37, 29, 3, 110033806882779829, 31, 3, 11, 5, 3, 7, 95625365406836620, 3, 5, 71, 3, 101, 7, 3, 13, 109, 3, 23, 5, 3, 19, 73, 3, 5, 11, 3, 7, 13, 3, 11781659693090045, 97, 3, 41, 5, 3, 11, 17, 3, 5, 19, 3, 293, 233, 3, 49078976239084167, 431, 3, 7, 5, 3, 181, 547, 3, 5, 7, 3, 331, 11, 3, 26311323981730501, 271, 3, 31, 5, 3, 677, 13, 3, 5, 47, 3, 92096785703531027, 92493428585590592, 3, 92396570046065928, 7, 3, 19, 5, 3, 71, 139, 3, 5, 29, 3, 23, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61926 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61926 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 495409≤d) (hi : d<496433) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61926+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
