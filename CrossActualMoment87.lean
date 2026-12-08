import RecoverCrossIndex
import CrossFast87Certs
import CrossWeight87First
import CrossWeight87Last
open private PrimeFourthUniversal.Cross.Split87.cert6 PrimeFourthUniversal.Cross.Split87.cert71 from CrossFast87Certs
set_option maxRecDepth 45000
set_option maxHeartbeats 80000000
namespace FourthKernel.Moments.CrossFastResult
open PrimeFourthCover PrimeFourthWide PrimeFourthUniversal.Cross FourthKernel.Tail
theorem residue87:indexMoment 87=109864663934383888:=by
  apply recover_cross_index (j:=6) (k:=71) (b:=1417710524) (s:=1021192007) (w:=396518517) (E:=31) (F:=30) (G:=29) (low:=446078987779512536) (pop:=366956105) (high:=74275271161572867)
  · exact cross_index_moment (r:=87) (E:=31) PrimeFourthUniversal.Cross.Split87.cert6 PrimeFourthUniversal.Cross.Split87.cert71 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (fun q h limit => by omega) (by decide)
  · exact cross_components_moment (k:=71) (s:=1021192007) (w:=396518517) (E:=31) (F:=30) (G:=29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) PrimeFourthUniversal.Cross.Split87.cert6
  · exact CrossFast87First.weighted
  · exact CrossFast87Last.recovered_population
  · exact CrossFast87Last.weighted
  · decide +kernel
#print axioms residue87
end FourthKernel.Moments.CrossFastResult
