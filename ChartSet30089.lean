import LinearChartForms
import Form30089x67
namespace Cofactor30089
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1505333286) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30089^2) : False := by
  apply PowerfulCofactorCharts.exclude 30089 1505333286 174 [(-21111,21440)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30089Form67.verified
end Cofactor30089
