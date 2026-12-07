import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [4443353663537785, 3, 13, 37, 3, 107, 9408518479876364, 3, 7, 5, 3, 6097939983446785, 101, 3, 5, 7, 3, 41, 17, 3, 479, 263, 3, 5343254007942812, 5, 3, 11, 6233255167805211, 3, 5, 3131421374118937, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29139 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29139 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 233113≤d) (hi : d<233369) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29139+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
