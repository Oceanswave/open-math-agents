import LinearChartForms
import Form34457x59
namespace Cofactor34457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1375264373) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34457^2) : False := by
  apply PowerfulCofactorCharts.exclude 34457 1375264373 186 [(-27495,20768)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34457Form59.verified
end Cofactor34457
