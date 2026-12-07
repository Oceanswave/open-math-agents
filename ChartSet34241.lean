import LinearChartForms
import Form34241x4
import Form34241x121
namespace Cofactor34241
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1381041962) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34241^2) : False := by
  apply PowerfulCofactorCharts.exclude 34241 1381041962 186 [(-34209,1480),(-4959,33880)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor34241Form4.verified
  · exact Cofactor34241Form121.verified
end Cofactor34241
