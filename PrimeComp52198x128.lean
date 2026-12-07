import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 19, 3, 38888873239234730, 5, 3, 7, 2303008050744359, 3, 5, 17, 3, 47, 7, 3, 137, 11074117367634025, 3, 31981467948008221, 5, 3, 113, 11, 3, 5, 37739308071104240, 3, 7, 151, 3, 13, 23, 3, 11, 5, 3, 71780253834370950, 509, 3, 5, 41, 3, 181, 13, 3, 59979628715374115, 34086190454127627, 3, 7, 5, 3, 167, 26239712245743322, 3, 5, 7, 3, 107, 19, 3, 72156674344268757, 17, 3, 31, 5, 3, 11, 6901790331409296, 3, 5, 271, 3, 39062313995367523, 30761031032289156, 3, 541, 7, 3, 17, 5, 3, 41, 13, 3, 5, 777248557595355, 3, 69962411352829438, 11, 3, 7, 31479090619005162, 3, 35573911423898346, 5, 3, 19, 7, 3, 5, 23, 3, 281, 251, 3, 37, 29, 3, 13, 5, 3, 7, 17, 3, 5, 19, 3, 139, 7, 3, 32658287953191610, 11, 3, 23, 5, 3, 15273446513330340]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52198 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52198 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 417585≤d) (hi : d<418609) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52198+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
