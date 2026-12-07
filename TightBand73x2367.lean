import TightSetup73
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def candidate73x2367 : List ℕ := [29, 3, 11, 67, 3, 7, 5, 3, 2070779319454, 2822893653008, 3, 5, 7, 3, 43, 17, 3, 152783435500, 6092389498488, 3, 13, 5, 3, 4828674924949, 11, 3, 5, 107, 3, 29, 127, 3, 17, 7, 3, 11, 5, 3, 71, 4646336474913, 3, 5, 7082803038392, 3, 168886173952, 23, 3, 7, 139, 3, 61, 5, 3, 19, 7, 3, 5, 11, 3, 13, 566473843882, 3, 5228601245192, 1039970264912, 3, 2162793439606, 5, 3, 7, 4907530553702, 3, 5, 13, 3, 59, 7, 3, 5741848212716, 31, 3, 2893634050452, 5, 3, 17, 653775033418, 3, 5, 29, 3, 7, 11, 3, 103, 7502349603695, 3, 6430019518451, 5, 3, 13, 109, 3, 5, 4487295169788, 3, 53, 4810129211833, 3, 4460603463936, 3181398580387, 3, 7, 5, 3, 3947324238148, 23, 3, 5, 7, 3, 930334346611, 101, 3, 2689685816010, 11, 3, 7844909037119, 5, 3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
theorem pass73x2367 : band asFor73 middle73 2367 candidate73x2367=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem rule73x2367 {a d : ℕ} (ac : a<73) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (lo : 18937≤d) (hi : d<19961) (big : 4578170<a*73*d) (mod : (a*73*d)%16=1) : Excludes (a*73*d) (a*73*d) := by
  obtain ⟨A,mem,rfl⟩:=lookup73 ac ap am
  apply at_band pass73x2367 mem ap (by decide) dp dm (by omega) _ big mod
  change d/8<2367+128
  omega
end PowerfulEuclid.PrimeFactorBound.TightTriple
