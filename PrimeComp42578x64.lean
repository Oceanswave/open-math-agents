import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 19133773727245802, 3, 38795881262395466, 2200678860906341, 3, 101, 11, 3, 7, 5, 3, 29, 71, 3, 5, 7, 3, 11, 24156013796814768, 3, 2387578114794320, 35632773660594812, 3, 499, 5, 3, 19, 32732343512664389, 3, 5, 13, 3, 36500405166917867, 13998751201420778, 3, 38113907617935938, 7, 3, 6773751471960968, 5, 3, 59, 17, 3, 5, 19, 3, 107, 7000095558448073, 3, 7, 10639174287152966, 3, 25228764140773087, 5, 3, 13, 7, 3, 5, 23, 3, 73]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 42578 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp42578 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 340625≤d) (hi : d<341137) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<42578+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
