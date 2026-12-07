import LinearChartForms
import Form30881x16
namespace Cofactor30881
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1479483970) (cop : x.Coprime y) (eq : x^4+y^4=b^3*30881^2) : False := by
  apply PowerfulCofactorCharts.exclude 30881 1479483970 176 [(-30369,5600)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor30881Form16.verified
end Cofactor30881
