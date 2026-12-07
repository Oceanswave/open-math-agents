import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 9419022572010941, 3, 11, 8071120531089424, 3, 17, 2666213106780359, 3, 7, 5, 3, 103, 281, 3, 5, 7, 3, 271, 190651295832509, 3, 8447514725115360, 23, 3, 277, 5, 3, 79, 19, 3, 5, 10887545943734342]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28403 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28403 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 227225≤d) (hi : d<227481) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28403+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
