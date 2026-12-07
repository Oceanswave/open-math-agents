import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x2613 : List ℕ := [5, 3, 1363051096028, 9138154378760, 3, 5, 23, 3, 13, 11, 3, 7, 3444912748431, 3, 6835117141930, 5, 3, 53, 7, 3, 5, 13, 3, 641718947741, 17, 3, 43, 5612571910573, 3, 23, 5, 3, 7, 7572034106815, 3, 5, 8953312690510, 3, 127, 7, 3, 17, 11, 3, 29, 5, 3, 13, 61, 3, 5, 1614233014540, 3, 7, 19, 3, 131, 41, 3, 4620157470850, 5, 3, 5870471408908, 79, 3, 5, 2245705425576, 3, 89, 43, 3, 109, 9010661110554, 3, 7, 5, 3, 8389607380678, 908668083634, 3, 5, 7, 3, 3567356081742, 1282947481923, 3, 11, 4642073083058, 3, 4161288404939, 5, 3, 17, 1978913005609, 3, 5, 6528319642104, 3, 23, 13, 3, 8492521996771, 7, 3, 261415682580, 5, 3, 47, 11, 3, 5, 19, 3, 113, 7536789161374, 3, 7, 3331735907194, 3, 11, 5, 3, 607393907375, 7, 3, 5, 17, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x2613 : band asFor41 middle41 2613 candidate41x2613=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x2613 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 20905≤d) (hi : d<21929) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x2613 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2613+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
