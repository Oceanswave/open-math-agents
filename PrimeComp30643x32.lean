import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 67, 7, 3, 11512105868303616, 5, 3, 11, 2100974568680895, 3, 5, 19, 3, 23, 6781233615967886, 3, 7, 61, 3, 13, 5, 3, 553481487488801, 7, 3, 5, 73, 3, 29, 11, 3, 211]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30643 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30643 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 245145≤d) (hi : d<245401) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30643+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
