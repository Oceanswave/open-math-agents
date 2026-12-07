import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 6880956898449327, 151, 3, 8898465892215561, 5, 3, 2286689607156371, 29, 3, 5, 8730774512948306, 3, 13, 317, 3, 11, 17, 3, 7, 5, 3, 19, 7624977669802527, 3, 5, 7, 3, 2121013898444253, 8314679989018771, 3, 43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 27763 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp27763 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 222105≤d) (hi : d<222361) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<27763+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
