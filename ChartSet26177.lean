import LinearChartForms
import Form26177x16
namespace Cofactor26177
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1651801739) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26177^2) : False := by
  apply PowerfulCofactorCharts.exclude 26177 1651801739 162 [(-25665,5152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26177Form16.verified
end Cofactor26177
