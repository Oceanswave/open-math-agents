import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 3, 5, 83, 3, 29, 7, 3, 7645198969573315, 13, 3, 5379144638371484, 5, 3, 1592528398141214, 17, 3, 5, 11, 3, 7, 5200826681429355, 3, 7985062801290344, 37, 3, 7134023095972650, 5, 3, 11, 1388062234055792, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 25011 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp25011 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 200089≤d) (hi : d<200345) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<25011+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
