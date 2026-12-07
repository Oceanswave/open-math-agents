import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 5, 2464184335854806, 3, 11, 233, 3, 7, 29, 3, 4712546552040713, 5, 3, 13644473863582213, 7, 3, 5, 23, 3, 11104475569661049, 97, 3, 5888654539963761, 10955717754143937, 3, 131, 5, 3, 7, 331, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30547 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30547 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 244377≤d) (hi : d<244633) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30547+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
