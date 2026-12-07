import TightSetup41
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate41x3253 : List ℕ := [3, 7, 12636959489522, 3, 71, 5, 3, 11, 7, 3, 5, 15014209315233, 3, 17, 59, 3, 874441934666, 8769997490731, 3, 14765079098741, 5, 3, 7, 13381044090103, 3, 5, 37, 3, 2788609059454, 7, 3, 13, 41, 3, 8488373072024, 5, 3, 4742723649369, 113, 3, 5, 19, 3, 7, 13, 3, 16242911116255, 17, 3, 17871683306157, 5, 3, 137, 16541444856873, 3, 5, 23, 3, 223780117394, 5523319196861, 3, 16204610046604, 11, 3, 7, 5, 3, 13125117596030, 163, 3, 5, 7, 3, 11, 43, 3, 4809173257290, 7518980314732, 3, 19, 5, 3, 5854696543767, 13, 3, 5, 10595582599978, 3, 1820313877078, 11090506883963, 3, 31, 7, 3, 17144373089464, 5, 3, 4250405483365, 17, 3, 5, 8726938863716, 3, 1628538020946, 107, 3, 7, 10077572817010, 3, 13, 5, 3, 5257343934768, 7, 3, 5, 18971119938205, 3, 149, 53, 3, 3790454358260, 13, 3, 1404513666174, 5, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass41x3253 : band asFor41 middle41 3253 candidate41x3253=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule41x3253 {a d : ℕ} (ac : a<41) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 26025≤d) (hi : d<27049) (big : 4578170<a*41*d) (mod : (a*41*d)%16=1) : Excludes (a*41*d) (a*41*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup41 ac ap am
  apply at_band pass41x3253 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<3253+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
