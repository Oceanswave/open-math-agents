import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [197, 3, 83, 5, 3, 17, 7, 3, 5, 9377551045388732, 3, 13, 15962402951951409, 3, 3265376954225864, 4539010110605344, 3, 19, 5, 3, 7, 89, 3, 5, 13, 3, 15630215265056565, 7, 3, 211, 11, 3, 13562298514983914, 5, 3, 5707806253865862, 19, 3, 5, 17, 3, 7, 107, 3, 4380232771935849, 11473751367148739, 3, 43, 5, 3, 13, 29, 3, 5, 19360895211218352, 3, 17, 8768025254285430, 3, 15244425737581345, 9584308607280255, 3, 7, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33810 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33810 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 270481≤d) (hi : d<270993) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33810+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
