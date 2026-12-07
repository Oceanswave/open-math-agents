import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [33790327122547537, 39085951227008597, 3, 19, 7073832331086503, 3, 41, 5, 3, 311, 173, 3, 5, 37071669988077092, 3, 13, 61, 3, 37, 7, 3, 569, 5, 3, 4178004856055434, 59, 3, 5, 13, 3, 11, 607, 3, 7, 29838270318524866, 3, 103, 5, 3, 46797745121183210, 7, 3, 5, 31967004996865713, 3, 17, 53, 3, 16144786066641913, 619, 3, 29, 5, 3, 7, 37, 3, 5, 409, 3, 19, 7, 3, 11, 18430467044480994, 3, 16045904712500277, 5, 3, 4513044707297876, 71, 3, 5, 109, 3, 7, 31, 3, 5907740761426869, 17, 3, 51564013840082500, 5, 3, 59, 11, 3, 5, 41, 3, 16681952119648053, 101, 3, 13, 37364497538135002, 3, 7, 5, 3, 53, 541, 3, 5, 7, 3, 13533052883256, 13, 3, 20705300718518798, 29, 3, 7203597522227119, 5, 3, 3392214519284327, 43, 3, 5, 11, 3, 33971300820951487, 137, 3, 34603756215128091, 7, 3, 16514091990494258, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47846 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47846 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 382769≤d) (hi : d<383793) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47846+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
