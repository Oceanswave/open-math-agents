import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3765 : List ℕ := [7, 3, 24564807098821, 5, 3, 18869703175941, 22718264477453, 3, 5, 109, 3, 17, 11, 3, 7, 22776219741450, 3, 79, 5, 3, 107, 7, 3, 5, 10755873830723, 3, 13, 23, 3, 127, 97, 3, 37, 5, 3, 7, 47, 3, 5, 13, 3, 26827514118689, 7, 3, 31, 11, 3, 22314069693859, 5, 3, 23, 12674556608416, 3, 5, 4492213971460, 3, 7, 3163835174609, 3, 23245484788788, 71, 3, 17, 5, 3, 13, 16216892570866, 3, 5, 37, 3, 9159071286077, 14025008345003, 3, 10994717764523, 31, 3, 7, 5, 3, 19, 29, 3, 5, 7, 3, 22625994373605, 28090512012566, 3, 11, 21985807952299, 3, 59, 5, 3, 16715085224409, 17, 3, 5, 19, 3, 157, 29453076217793, 3, 13, 7, 3, 22192628756951, 5, 3, 29, 11, 3, 5, 1760267375575, 3, 61, 13, 3, 7, 25434923551200, 3, 11, 5, 3, 7576812298987, 7, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3765 : band asFor41 middle41 3765 candidate41x3765=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3765 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 30121≤d) (hi : d<31145) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3765 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3765+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
