import LinearChartForms
import Form43753x83
namespace Cofactor43753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1172823366) (cop : x.Coprime y) (eq : x^4+y^4=b^3*43753^2) : False := by
  apply PowerfulCofactorCharts.exclude 43753 1172823366 210 [(-29975,31872)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor43753Form83.verified
end Cofactor43753
