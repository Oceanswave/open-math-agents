import Form17009x25
import Form17009x80
namespace Cofactor17009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2201837751) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17009^2) : False := by
  apply PowerfulCofactorCharts.exclude 17009 2201837751 131 [(-15759,6400),(-4209,16480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17009Form25.verified
  · exact Cofactor17009Form80.verified
end Cofactor17009
