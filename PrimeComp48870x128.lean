import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [35096806659325692, 3, 23, 5, 3, 13, 39430979087919169, 3, 5, 127, 3, 57584436169957906, 54187768302049742, 3, 56924576128071045, 263, 3, 7, 5, 3, 227, 79, 3, 5, 7, 3, 443, 29736999482389390, 3, 11, 37, 3, 29392414780794931, 5, 3, 151, 50972996825570328, 3, 5, 17811811905390667, 3, 17, 29, 3, 13, 7, 3, 42258224404005966, 5, 3, 229, 11, 3, 5, 31006488087646045, 3, 137, 13, 3, 7, 52178257541754947, 3, 11, 5, 3, 67, 7, 3, 5, 107, 3, 23, 39270357615018087, 3, 322651625552428, 17, 3, 101, 5, 3, 7, 19, 3, 5, 11, 3, 457, 7, 3, 41, 61, 3, 17, 5, 3, 11, 13, 3, 5, 12484736363639658, 3, 7, 401, 3, 37, 27505334325700053, 3, 7720143780362006, 5, 3, 139, 71, 3, 5, 34041090834181242, 3, 6151607556077311, 11, 3, 19, 45485087762176337, 3, 7, 5, 3, 27885698533276071, 17, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48870 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48870 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 390961≤d) (hi : d<391985) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48870+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
