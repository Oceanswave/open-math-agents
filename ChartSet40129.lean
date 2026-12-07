import LinearChartForms
import Form40129x135
namespace Cofactor40129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1242411920) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40129^2) : False := by
  apply PowerfulCofactorCharts.exclude 40129 1242411920 201 [(-3679,39960)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40129Form135.verified
end Cofactor40129
