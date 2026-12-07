import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 17, 607, 3, 5, 7, 3, 11, 31, 3, 46086866985459339, 20979156108730818, 3, 13, 5, 3, 29, 167, 3, 5, 14040882839609517, 3, 22868320691369615, 211, 3, 36031790497642144, 7, 3, 19, 5, 3, 127, 20271879289203818, 3, 5, 17, 3, 25610595164402562, 16156998502898128, 3, 7, 499, 3, 239, 5, 3, 17050585645898838, 7, 3, 5, 22989119434472146, 3, 13, 10772014985917284, 3, 41119948856943587, 18674167911779691, 3, 23, 5, 3, 7, 11, 3, 5, 13, 3, 67, 7, 3, 31, 37, 3, 11, 5, 3, 41, 103, 3, 5, 149, 3, 7, 17042416722410480, 3, 19, 17, 3, 30459759910944040, 5, 3, 13, 4971408661933274, 3, 5, 11, 3, 193, 421, 3, 61, 31, 3, 7, 5, 3, 11, 131, 3, 5, 7, 3, 227, 269, 3, 45879874176953477, 41541271534120291, 3, 229, 5, 3, 109, 49834467888053432, 3, 5, 83, 3, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46054 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 368433≤d) (hi : d<369457) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46054+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
