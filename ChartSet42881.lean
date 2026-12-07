import LinearChartForms
import Form42881x80
import Form42881x95
namespace Cofactor42881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1188669806) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42881^2) : False := by
  apply PowerfulCofactorCharts.exclude 42881 1188669806 208 [(-30081,30560),(-24831,34960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42881Form80.verified
  · exact Cofactor42881Form95.verified
end Cofactor42881
