import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 7, 3, 11, 5, 3, 68139526058322990, 439, 3, 5, 223, 3, 311, 13, 3, 7, 89, 3, 23, 5, 3, 62015425551798602, 7, 3, 5, 11, 3, 31, 17, 3, 19, 317, 3, 29926564158412085, 5, 3, 7, 43, 3, 5, 131, 3, 229, 7, 3, 17, 47, 3, 29, 5, 3, 23781885121790467, 13, 3, 5, 67, 3, 7, 11, 3, 599, 36094633136714145, 3, 271, 5, 3, 457, 49023301579934012, 3, 5, 68582237531284715, 3, 67515633117177974, 18603885812307850, 3, 27207269360651652, 37, 3, 7, 5, 3, 80334121719898501, 29078501764508327, 3, 5, 7, 3, 19, 239, 3, 53, 11, 3, 47, 5, 3, 17, 79775962781876158, 3, 5, 103, 3, 11, 10254934013386130, 3, 59, 7, 3, 59403228581880833, 5, 3, 19780256624096439, 23021509977573771, 3, 5, 54151560352372583, 3, 13, 151, 3, 7, 197, 3, 43, 5, 3, 79, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54374 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54374 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 434993≤d) (hi : d<436017) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54374+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
