import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 11, 3, 47, 439, 3, 40618688363272435, 43178245865283660, 3, 36537857928025392, 5, 3, 7, 17, 3, 5, 523, 3, 101418902697606, 7, 3, 2987670222280828, 44418363051431598, 3, 181, 5, 3, 19132434839156358, 193, 3, 5, 19, 3, 7, 11, 3, 31, 18490678876487480, 3, 18555712741748511, 5, 3, 29, 431, 3, 5, 103, 3, 5495207919146659, 503, 3, 13, 101, 3, 7, 5, 3, 23, 59, 3, 5, 7, 3, 972299421993364, 13, 3, 7742626197018670, 11, 3, 19, 5, 3, 487, 233, 3, 5, 44764345306914308, 3, 11, 37, 3, 17, 7, 3, 53, 5, 3, 25085712037082470, 19, 3, 5, 44004129173724948, 3, 563, 43, 3, 7, 47, 3, 79, 5, 3, 27607479474709047, 7, 3, 5, 257, 3, 83, 14841301043424417, 3, 11, 11900330936026898, 3, 18486605538123843, 5, 3, 7, 281, 3, 5, 6253818657808398, 3, 151, 7, 3, 19, 42825980874765083]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45158 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45158 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 361265≤d) (hi : d<362289) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45158+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
