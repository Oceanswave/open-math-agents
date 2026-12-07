import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [14198287124025565, 5, 3, 3769230817796029, 13, 3, 5, 12371804184429421, 3, 19, 12766282337796213, 3, 2735267420327059, 7, 3, 7375025106073488, 5, 3, 97, 4663536011087698, 3, 5, 43, 3, 89, 4924718838819610, 3, 7, 17, 3, 13, 5, 3, 433, 7, 3, 5, 3697320577350960, 3, 191, 10348645863627825, 3, 14365404052207165, 13, 3, 17, 5, 3, 7, 11, 3, 5, 31, 3, 23, 7, 3, 7133016155648089, 41, 3, 11, 5, 3, 7562467784249497]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33362 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33362 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 266897≤d) (hi : d<267409) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33362+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
