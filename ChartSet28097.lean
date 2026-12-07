import LinearChartForms
import Form28097x116
namespace Cofactor28097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1575667341) (cop : x.Coprime y) (eq : x^4+y^4=b^3*28097^2) : False := by
  apply PowerfulCofactorCharts.exclude 28097 1575667341 168 [(-1185,28072)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor28097Form116.verified
end Cofactor28097
