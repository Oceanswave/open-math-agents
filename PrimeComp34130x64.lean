import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [137, 7, 3, 5, 12646095046169695, 3, 347, 11, 3, 10805409816684914, 113, 3, 71, 5, 3, 7, 13, 3, 5, 104114029587922, 3, 29, 7, 3, 10687562518222174, 17, 3, 263, 5, 3, 6217863996725167, 18587680012443948, 3, 5, 16983686488538407, 3, 7, 157, 3, 19, 11, 3, 13, 5, 3, 23, 373, 3, 5, 14397592462658988, 3, 11, 19783589322198033, 3, 9791095828797564, 13, 3, 7, 5, 3, 4129982652066059, 523, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34130 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34130 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 273041≤d) (hi : d<273553) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34130+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
