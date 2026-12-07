import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 17, 3, 5, 33265715796140973, 3, 47, 19, 3, 7, 103, 3, 71, 5, 3, 127, 7, 3, 5, 197, 3, 27357556780400605, 11, 3, 151, 43253337794743700, 3, 20990031700628755, 5, 3, 7, 45096900136781834, 3, 5, 239, 3, 1249543718114423, 7, 3, 8492607808465514, 31, 3, 13, 5, 3, 19, 23, 3, 5, 15243370486679575, 3, 7, 17, 3, 173, 11, 3, 13528696954371484, 5, 3, 251, 41577145291083743, 3, 5, 19, 3, 11, 29, 3, 17, 61, 3, 7, 5, 3, 269, 53, 3, 5, 7, 3, 13, 41, 3, 28103863103364636, 5330232735218847, 3, 46709913284751333, 5, 3, 317, 563, 3, 5, 13, 3, 29, 15056327823582684, 3, 11, 7, 3, 19, 5, 3, 5395267591930986, 193, 3, 5, 56252713889350840, 3, 37, 33486423975526534, 3, 7, 23, 3, 53421718525253108, 5, 3, 13, 7, 3, 5, 449, 3, 79]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47974 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47974 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 383793≤d) (hi : d<384817) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47974+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
