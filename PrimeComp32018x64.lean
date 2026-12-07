import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 31, 3, 2908242428716145, 19, 3, 7, 11, 3, 13, 5, 3, 17, 7, 3, 5, 29, 3, 11, 197, 3, 5903704635671535, 13, 3, 14089852130932689, 5, 3, 7, 3367913481946140, 3, 5, 12510982174426022, 3, 43, 7, 3, 347, 2134206377541281, 3, 337, 5, 3, 19, 11834293957286008, 3, 5, 17, 3, 7, 41, 3, 11, 8227332544123694, 3, 15227006814417278, 5, 3, 137, 12732905256733755, 3, 5, 13, 3, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32018 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32018 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 256145≤d) (hi : d<256657) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32018+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
