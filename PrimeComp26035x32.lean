import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 31, 19, 3, 7, 41, 3, 8166099806973814, 5, 3, 139, 7, 3, 5, 1171376677410338, 3, 7484575811555936, 11, 3, 5734078905148784, 1950790401354415, 3, 5879593745885695, 5, 3, 7, 141709276637385, 3, 5, 1330072007251402, 3, 6762681804866111]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 26035 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp26035 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 208281≤d) (hi : d<208537) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<26035+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
