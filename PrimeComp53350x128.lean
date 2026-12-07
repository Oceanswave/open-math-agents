import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 53, 61, 3, 11, 62730298851379223, 3, 23, 5, 3, 7, 75002888166981426, 3, 5, 10088494680890720, 3, 131, 7, 3, 109, 419, 3, 73, 5, 3, 34806013114599655, 11, 3, 5, 43, 3, 7, 17, 3, 29282545775688808, 8986657469338497, 3, 11, 5, 3, 431, 101, 3, 5, 79, 3, 18996862144926120, 19, 3, 13, 83, 3, 7, 5, 3, 47570756534609502, 9719575558395857, 3, 5, 7, 3, 89, 13, 3, 37, 331, 3, 59, 5, 3, 11, 72502369129360328, 3, 5, 67, 3, 23, 32971299579445514, 3, 74606246356277189, 7, 3, 59721831453468352, 5, 3, 19, 29, 3, 5, 48610886698296031, 3, 16383080964924015, 11, 3, 7, 73, 3, 137, 5, 3, 17, 7, 3, 5, 19, 3, 191, 53, 3, 97, 10246298589128840, 3, 211, 5, 3, 7, 619, 3, 5, 41, 3, 31, 7, 3, 61, 11, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 53350 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp53350 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 426801≤d) (hi : d<427825) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<53350+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
