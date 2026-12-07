import LinearChartForms
import Form41849x43
namespace Cofactor41849
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1208132158) (cop : x.Coprime y) (eq : x^4+y^4=b^3*41849^2) : False := by
  apply PowerfulCofactorCharts.exclude 41849 1208132158 205 [(-38151,17200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor41849Form43.verified
end Cofactor41849
