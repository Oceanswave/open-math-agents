import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 3, 5, 11416360838586787, 3, 7, 71, 3, 37, 9194908324892323, 3, 8132739327250687, 5, 3, 7442811532751148, 17, 3, 5, 11, 3, 5153711513571560, 19, 3, 10309519715346380, 18049185506935143, 3, 7, 5, 3, 11, 11233129547359825, 3, 5, 7, 3, 41, 23, 3, 14249547864994060, 16526966746141197, 3, 4534020616503399, 5, 3, 13, 37, 3, 5, 281, 3, 31, 11, 3, 6365713688826874, 7, 3, 5908109216306559, 5, 3, 19, 79, 3, 5, 5257114023592204]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 33426 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp33426 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 267409≤d) (hi : d<267921) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<33426+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
