import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29, 5, 3, 19911148290793936, 7, 3, 5, 11, 3, 13, 19680113085027548, 3, 113, 149, 3, 15806329428982630, 5, 3, 7, 30236351018804543, 3, 5, 13, 3, 35661059951586625, 7, 3, 18407930106325347, 71, 3, 23, 5, 3, 409, 61, 3, 5, 26125876054005868, 3, 7, 11, 3, 419, 12035397808302010, 3, 19, 5, 3, 13, 47, 3, 5, 593, 3, 10673199608109606, 17, 3, 31, 29, 3, 7, 5, 3, 46324104282755571, 19, 3, 5, 7, 3, 37, 73, 3, 17, 11, 3, 89, 5, 3, 277, 11699596163343705, 3, 5, 311, 3, 11, 43563326938938796, 3, 13, 7, 3, 2376735623812604, 5, 3, 896892589887336, 137, 3, 5, 337, 3, 23, 13, 3, 7, 41, 3, 443, 5, 3, 263, 7, 3, 5, 43, 3, 59, 257, 3, 11, 20202646384845601, 3, 43382009277711149, 5, 3, 7, 617, 3, 5, 18962189892286073]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 47462 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp47462 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 379697≤d) (hi : d<380721) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<47462+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
