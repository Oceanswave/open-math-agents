import Form2993x17
import Form2993x28
namespace Cofactor2993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7011861941) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2993^2) : False := by
  apply PowerfulCofactorCharts.exclude 2993 7011861941 55 [(-2415,1768),(-1425,2632)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor2993Form17.verified
  · exact Cofactor2993Form28.verified
end Cofactor2993
