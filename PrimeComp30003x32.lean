import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 11395610739709170, 5906643417308792, 3, 5, 6499134394581391, 3, 11443711458118041, 11, 3, 10739230478636019, 7, 3, 41, 5, 3, 137, 3988854665485935, 3, 5, 17, 3, 9522218647315622, 19, 3, 7, 37, 3, 3002421004780640, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 30003 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp30003 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 240025≤d) (hi : d<240281) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<30003+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
