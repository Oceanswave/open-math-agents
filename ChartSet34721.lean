import LinearChartForms
import Form34721x64
namespace Cofactor34721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1368284323) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34721^2) : False := by
  apply PowerfulCofactorCharts.exclude 34721 1368284323 187 [(-26529,22400)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34721Form64.verified
end Cofactor34721
