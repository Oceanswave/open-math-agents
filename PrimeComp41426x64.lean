import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 19, 3, 271, 11, 3, 7, 5, 3, 211, 26701116579307804, 3, 5, 7, 3, 11, 22704838198429125, 3, 1907184364613517, 131, 3, 24214753267997562, 5, 3, 223, 6166479938176994, 3, 5, 541, 3, 41, 61, 3, 29, 7, 3, 430111808517055, 5, 3, 13, 23, 3, 5, 11908744649861494, 3, 20837753345668590, 27390095460338655, 3, 7, 15294326980742845, 3, 389, 5, 3, 22886189081289857, 7, 3, 5, 19, 3, 20702091535073933, 12612992486206442, 3, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 41426 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp41426 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 331409≤d) (hi : d<331921) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<41426+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
