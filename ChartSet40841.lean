import LinearChartForms
import Form40841x29
namespace Cofactor40841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1227929942) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40841^2) : False := by
  apply PowerfulCofactorCharts.exclude 40841 1227929942 203 [(-39159,11600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40841Form29.verified
end Cofactor40841
