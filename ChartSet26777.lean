import LinearChartForms
import Form26777x91
namespace Cofactor26777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1627033726) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26777^2) : False := by
  apply PowerfulCofactorCharts.exclude 26777 1627033726 164 [(-10215,24752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26777Form91.verified
end Cofactor26777
