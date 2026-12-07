import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 7, 13, 3, 353, 5, 3, 17, 7, 3, 5, 157, 3, 41, 11, 3, 37, 97, 3, 283, 5, 3, 7, 349, 3, 5, 461, 3, 13, 7, 3, 593, 47, 3, 107, 5, 3, 16926770128257782, 2307501016880286, 3, 5, 13, 3, 7, 19, 3, 43, 11, 3, 59, 5, 3, 43985831618714343, 23, 3, 5, 31, 3, 11, 227, 3, 71, 67, 3, 7, 5, 3, 13, 103, 3, 5, 7, 3, 29, 31793176098622866, 3, 23, 43507127849216015, 3, 47, 5, 3, 19, 509, 3, 5, 101, 3, 53, 43, 3, 11, 7, 3, 73, 5, 3, 241, 10241333765377261, 3, 5, 19, 3, 13604783204717555, 44905438492679260, 3, 7, 79, 3, 17, 5, 3, 307, 7, 3, 5, 31685449957019354, 3, 31, 13, 3, 181, 23, 3, 11, 5, 3, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44518 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44518 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 356145≤d) (hi : d<357169) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44518+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
