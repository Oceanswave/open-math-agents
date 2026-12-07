import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3893 : List ℕ := [5, 8712823890287, 3, 71, 826621408568, 3, 6255619790738, 41, 3, 19, 5, 3, 7, 8362969253754, 3, 5, 11, 3, 67, 7, 3, 173, 3488589807514, 3, 4736595511294, 5, 3, 11, 13, 3, 5, 11457359963081, 3, 7, 89, 3, 17, 23, 3, 83, 5, 3, 26618024200520, 18924053478600, 3, 5, 10360206938105, 3, 41, 11, 3, 139, 37, 3, 7, 5, 3, 29292569857740, 73, 3, 5, 7, 3, 3471823690612, 21239720579800, 3, 19, 13, 3, 29, 5, 3, 2022906014469, 24554214534628, 3, 5, 113, 3, 7254119982546, 43, 3, 27757622962845, 7, 3, 31795629011490, 5, 3, 17, 31409062940989, 3, 5, 346653072154, 3, 11, 167, 3, 7, 137, 3, 109, 5, 3, 31, 7, 3, 5, 13, 3, 14728424481247, 101, 3, 103, 179, 3, 22905066232233, 5, 3, 7, 27389505435453, 3, 5, 17, 3, 19, 7, 3, 11, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3893 : band asFor41 middle41 3893 candidate41x3893=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3893 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 31145≤d) (hi : d<32169) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3893 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3893+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
