import LinearChartForms
import Form21097x19
import Form21097x96
namespace Cofactor21097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1907322063) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21097^2) : False := by
  apply PowerfulCofactorCharts.exclude 21097 1907322063 146 [(-20375,5472),(-2665,20928)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor21097Form19.verified
  · exact Cofactor21097Form96.verified
end Cofactor21097
