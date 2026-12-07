import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [84041751678087395, 3, 11, 7, 3, 85283373594887392, 5, 3, 37, 71, 3, 5, 100229924580436938, 3, 23, 47, 3, 7, 31, 3, 29, 5, 3, 379, 7, 3, 5, 439, 3, 94547891229378466, 13, 3, 131, 17, 3, 11, 5, 3, 7, 193, 3, 5, 16567010034212680, 3, 9949345728772304, 7, 3, 463, 38435382293451499, 3, 17, 5, 3, 199, 88396399650903793, 3, 5, 11, 3, 7, 23, 3, 47, 691, 3, 95907253804339853, 5, 3, 11, 13, 3, 5, 77314762065921077, 3, 61, 54440432910740876, 3, 93429131748340389, 29, 3, 7, 5, 3, 19, 17, 3, 5, 7, 3, 53, 11, 3, 79, 9442243432753143, 3, 13, 5, 3, 239, 98335849060929021, 3, 5, 19, 3, 82597103464342450, 103, 3, 29, 7, 3, 29905235312442437, 5, 3, 63887213078327391, 223, 3, 5, 44827289886280249, 3, 37, 41, 3, 7, 11, 3, 25280235097191734, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 59622 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp59622 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 476977≤d) (hi : d<478001) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<59622+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
