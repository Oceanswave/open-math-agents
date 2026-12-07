import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [241, 17, 3, 5, 37, 3, 7, 27913891397730391, 3, 11, 101, 3, 167, 5, 3, 29, 109, 3, 5, 89, 3, 13, 4133370868257726, 3, 83, 18793452283491979, 3, 7, 5, 3, 233, 11, 3, 5, 7, 3, 48190548572731113, 19, 3, 3826371448551433, 26545078203338275, 3, 11, 5, 3, 379, 467, 3, 5, 18285784702562093, 3, 29511266930050352, 17, 3, 59, 7, 3, 55779993996385383, 5, 3, 13, 30093193382984069, 3, 5, 11, 3, 18005788459894305, 23, 3, 7, 1751663091948737, 3, 491, 5, 3, 11, 7, 3, 5, 163, 3, 25763689290030492, 523, 3, 307, 55696848784933344, 3, 27883916377208261, 5, 3, 7, 16002436298134732, 3, 5, 19, 3, 19541945904002094, 7, 3, 13, 5663446266267525, 3, 29, 5, 3, 73, 18464009514556284, 3, 5, 53674559846282260, 3, 7, 13, 3, 41, 37, 3, 44590448115603122, 5, 3, 17, 34374167054969781, 3, 5, 587, 3, 31, 47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48230 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48230 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 385841≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48230+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
