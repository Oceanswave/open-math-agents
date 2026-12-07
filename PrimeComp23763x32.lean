import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 1454121449999194, 6634805962254770, 3, 5, 29, 3, 7, 13, 3, 89, 11, 3, 37, 5, 3, 103, 2812595285420415, 3, 5, 149, 3, 11, 6277903286290608, 3, 5158543404951830, 601783592726930, 3, 7, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 23763 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp23763 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 190105≤d) (hi : d<190361) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<23763+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
