import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 3, 191, 29, 3, 7, 419, 3, 337, 5, 3, 179777873370829, 7, 3, 5, 2816747217920429, 3, 4219882698290717, 269, 3, 2820906462705010, 11, 3, 23, 5, 3, 7, 17, 3, 5, 3554157031597759, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 21939 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp21939 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 175513≤d) (hi : d<175769) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<21939+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
