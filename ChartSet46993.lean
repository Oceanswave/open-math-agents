import LinearChartForms
import Form46993x137
namespace Cofactor46993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1118276127) (cop : x.Coprime y) (eq : x^4+y^4=b^3*46993^2) : False := by
  apply PowerfulCofactorCharts.exclude 46993 1118276127 217 [(-9455,46032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor46993Form137.verified
end Cofactor46993
