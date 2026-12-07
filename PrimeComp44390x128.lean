import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [13, 19, 3, 5, 53, 3, 173, 163, 3, 18300426063709270, 7, 3, 101, 5, 3, 137, 17, 3, 5, 47, 3, 11, 36556170402206649, 3, 7, 21829533184979285, 3, 29, 5, 3, 38526716020167833, 7, 3, 5, 239, 3, 293, 9120266637323, 3, 13, 897833771804544, 3, 44669322142139752, 5, 3, 7, 83, 3, 5, 15347146212390221, 3, 8395571808009561, 7, 3, 11, 107, 3, 53, 5, 3, 31, 25837773929079224, 3, 5, 41881360409260627, 3, 7, 17, 3, 179, 37, 3, 32844212096954576, 5, 3, 33687825403150617, 11, 3, 5, 31520940435268187, 3, 359, 22982907434958169, 3, 17, 29, 3, 7, 5, 3, 37252478805151205, 13, 3, 5, 7, 3, 19, 479, 3, 5209844224931564, 41, 3, 3673640432783493, 5, 3, 149, 42681059820923691, 3, 5, 11, 3, 577, 23, 3, 29, 7, 3, 13, 5, 3, 11, 89, 3, 5, 26021691060697847, 3, 6906920840528123, 15705625255416390]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44390 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44390 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 355121≤d) (hi : d<356145) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44390+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
