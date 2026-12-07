import TightSetup193
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate193x281 : List ℕ := [13, 37, 3, 7627505635, 8431783856, 3, 6947844832, 5, 3, 11, 17, 3, 5, 13, 3, 23, 8977041799, 3, 10226552446, 7, 3, 11400857277, 5, 3, 6912542287, 31, 3, 5, 6855367183, 3, 19, 11, 3, 7, 12545141535, 3, 43, 5, 3, 13, 7, 3, 5, 10593375407, 3, 3800158763, 3771621008, 3, 11849315345, 19, 3, 13441307987, 5, 3, 7, 5111284121, 3, 5, 2601240738, 3, 6062373478, 7, 3, 14878787002, 11, 3, 4479009191, 5, 3, 6457882539, 53, 3, 5, 17013258988, 3, 7, 8625001090, 3, 13, 43, 3, 4464890484, 5, 3, 23, 29, 3, 5, 2195739525, 3, 19755986728, 13, 3, 41, 13705521274, 3, 7, 5, 3, 22455941969, 10392560232, 3, 5, 7, 3, 13434291849, 19, 3, 11, 7010065331, 3, 16640208188, 5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass193x281 : band asFor193 middle193 281 candidate193x281=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule193x281 {a d : ℕ} (ac : a<193) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 2249≤d) (hi : d<3273) (big : 4578170<a*193*d) (mod : (a*193*d)%16=1) : Excludes (a*193*d) (a*193*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup193 ac ap am
  apply at_band pass193x281 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<281+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
