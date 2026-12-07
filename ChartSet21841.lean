import LinearChartForms
import Form21841x104
namespace Cofactor21841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1863757862) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21841^2) : False := by
  apply PowerfulCofactorCharts.exclude 21841 1863757862 148 [(-209,21840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21841Form104.verified
end Cofactor21841
