import LinearChartForms
import Form40361x19
namespace Cofactor40361
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1237646322) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40361^2) : False := by
  apply PowerfulCofactorCharts.exclude 40361 1237646322 201 [(-39639,7600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40361Form19.verified
end Cofactor40361
