import LinearChartForms
import Form26921x5
namespace Cofactor26921
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1621226556) (cop : x.Coprime y) (eq : x^4+y^4=b^3*26921^2) : False := by
  apply PowerfulCofactorCharts.exclude 26921 1621226556 165 [(-26871,1640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor26921Form5.verified
end Cofactor26921
