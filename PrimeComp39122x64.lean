import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 5, 3, 13, 10181358631634868, 3, 5, 7, 3, 11, 37, 3, 337, 29516316210122385, 3, 73, 5, 3, 521, 220138180447277, 3, 5, 7075275931193260, 3, 43, 19, 3, 31, 7, 3, 293, 5, 3, 18723444260864152, 5654506485441810, 3, 5, 18862003997400044, 3, 30685857662592307, 4231072480646333, 3, 7, 13408845586193716, 3, 431, 5, 3, 17, 7, 3, 5, 79, 3, 25798394503633048, 13, 3, 379, 31, 3, 331, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39122 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39122 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 312977≤d) (hi : d<313489) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39122+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
