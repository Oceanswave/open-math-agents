import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 59, 6095886328905758, 3, 151, 11, 3, 7, 5, 3, 5393896876357973, 47, 3, 5, 7, 3, 11, 9773029948191223, 3, 19, 13, 3, 23, 5, 3, 318994142892747, 43, 3, 5, 7811698384195118, 3, 419]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 29875 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp29875 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 239001≤d) (hi : d<239257) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<29875+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
