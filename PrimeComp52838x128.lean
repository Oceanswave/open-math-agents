import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 149, 3, 79, 7, 3, 57313368416987318, 50792440780733113, 3, 619, 5, 3, 157, 23, 3, 5, 41, 3, 7, 70916414960373026, 3, 11, 71435424407986166, 3, 45140836239144003, 5, 3, 19, 13, 3, 5, 47, 3, 15285795831187088, 17, 3, 23, 52862717285714281, 3, 7, 5, 3, 433, 11, 3, 5, 7, 3, 59, 9969036004809269, 3, 17, 54871189349918937, 3, 11, 5, 3, 41, 37, 3, 5, 137, 3, 47706529329481440, 83, 3, 12196337703775029, 7, 3, 66590591642179887, 5, 3, 34111421479928459, 38629367581296203, 3, 5, 11, 3, 47, 349, 3, 7, 23, 3, 19, 5, 3, 11, 7, 3, 5, 103, 3, 13, 48949663508748327, 3, 73, 42073969338096692, 3, 38060608443534632, 5, 3, 7, 19, 3, 5, 13, 3, 467, 7, 3, 43, 34670912917961761, 3, 32214268103612679, 5, 3, 67, 40941744191708675, 3, 5, 431, 3, 7, 43200754737488157, 3, 47285288587973335, 181]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52838 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52838 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 422705≤d) (hi : d<423729) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52838+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
