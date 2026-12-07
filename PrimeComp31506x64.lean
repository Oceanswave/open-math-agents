import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 3, 5, 19, 3, 79, 29, 3, 61, 53, 3, 89, 5, 3, 7, 4163065124137963, 3, 5, 6185776632453309, 3, 13084041449349999, 7, 3, 3868287772988612, 11, 3, 149, 5, 3, 43, 3501500039903699, 3, 5, 7910649825185978, 3, 7, 167, 3, 409, 73, 3, 19, 5, 3, 832792687221171, 13166955423620382, 3, 5, 17, 3, 12231452848857485, 6980165356991768, 3, 13, 15985327820484272, 3, 7, 5, 3, 373, 19, 3, 5, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 31506 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp31506 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 252049≤d) (hi : d<252561) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<31506+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
