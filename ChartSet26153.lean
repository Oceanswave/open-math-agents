import LinearChartForms
import Form26153x92
namespace Cofactor26153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1652812131) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26153^2) : False := by
  apply PowerfulCofactorCharts.exclude 26153 1652812131 162 [(-9225,24472)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26153Form92.verified
end Cofactor26153
