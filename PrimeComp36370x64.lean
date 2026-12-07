import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 41, 3, 2748932385689138, 397, 3, 233, 5, 3, 8946015201096419, 11, 3, 5, 29, 3, 3212820287187274, 97, 3, 23968349954783068, 31, 3, 7, 5, 3, 13, 15270790122129054, 3, 5, 7, 3, 24146130098020476, 16729995847495786, 3, 179, 227, 3, 17663970584144102, 5, 3, 163, 19, 3, 5, 11, 3, 17, 565933502584584, 3, 47, 7, 3, 18035553450761072, 5, 3, 11, 433, 3, 5, 23, 3, 37, 24076955877943123, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 36370 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp36370 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 290961≤d) (hi : d<291473) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<36370+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
