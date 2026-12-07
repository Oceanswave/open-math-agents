import LinearChartForms
import Form40057x104
import Form40057x139
namespace Cofactor40057
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1243900247) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40057^2) : False := by
  apply PowerfulCofactorCharts.exclude 40057 1243900247 201 [(-18425,35568),(-1415,40032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor40057Form104.verified
  · exact Cofactor40057Form139.verified
end Cofactor40057
