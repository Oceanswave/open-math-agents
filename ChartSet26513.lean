import LinearChartForms
import Form26513x88
namespace Cofactor26513
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1637816542) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26513^2) : False := by
  apply PowerfulCofactorCharts.exclude 26513 1637816542 163 [(-11025,24112)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26513Form88.verified
end Cofactor26513
