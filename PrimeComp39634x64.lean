import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 109, 9837437623356006, 3, 5, 233, 3, 19, 103, 3, 239, 13, 3, 7, 5, 3, 37, 5121214766423692, 3, 5, 7, 3, 281, 10103237575363470, 3, 11, 19, 3, 43, 5, 3, 12608035144941835, 223, 3, 5, 21433841841942140, 3, 13, 23, 3, 503, 7, 3, 53, 5, 3, 17, 11, 3, 5, 13, 3, 31718990586105939, 37, 3, 7, 29, 3, 11, 5, 3, 23, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39634 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39634 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 317073≤d) (hi : d<317585) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39634+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
