import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 59, 3, 3054392637833338, 307, 3, 17, 5, 3, 14912097107851176, 499, 3, 5, 61, 3, 67, 13324405253417227, 3, 7818487642918864, 353, 3, 7, 5, 3, 40374962542861778, 13, 3, 5, 7, 3, 33307359650680324, 23, 3, 11, 12311795858893700, 3, 27892434306725919, 5, 3, 17662457288681802, 17, 3, 5, 233, 3, 16565923204119760, 19, 3, 467, 7, 3, 13, 5, 3, 23, 11, 3, 5, 21141783372882480, 3, 59, 73, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 43090 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp43090 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 344721≤d) (hi : d<345233) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<43090+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
