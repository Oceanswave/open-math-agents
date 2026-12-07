import TightSetup97
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate97x450 : List ℕ := [13, 3, 11090473660, 5, 3, 11, 41, 3, 5, 30150017832, 3, 7, 20608500730, 3, 47, 61, 3, 37, 5, 3, 24386488325, 15672493656, 3, 5, 26582562469, 3, 13, 11, 3, 29303591659, 23, 3, 7, 5, 3, 8277840815, 40397698595, 3, 5, 7, 3, 13017077890, 31, 3, 59, 17, 3, 41, 5, 3, 59951993338, 19, 3, 5, 37, 3, 58112628044, 58377519609, 3, 42937746361, 7, 3, 17, 5, 3, 13, 8173847628, 3, 5, 15663043054, 3, 11, 15423941471, 3, 7, 16415098275, 3, 30488626871, 5, 3, 27054002981, 7, 3, 5, 27007271188, 3, 34098860883, 7042792602, 3, 19, 29, 3, 4754155122, 5, 3, 7, 17, 3, 5, 23, 3, 9258061597, 7, 3, 11, 46014962981, 3, 29648458307, 5, 3, 36093871191, 67, 3, 5, 71149794138, 3, 7, 13, 3, 29, 68000381689, 3, 23, 5, 3, 43, 11, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass97x450 : band asFor97 middle97 450 candidate97x450=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule97x450 {a d : ℕ} (ac : a<97) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 3601≤d) (hi : d<4625) (big : 4578170<a*97*d) (mod : (a*97*d)%16=1) : Excludes (a*97*d) (a*97*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup97 ac ap am
  apply at_band pass97x450 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<450+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
