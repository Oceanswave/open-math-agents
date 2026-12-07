import LinearChartForms
import Form34313x88
namespace Cofactor34313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1379109364) (cop : x.Coprime y) (eq : x^4+y^4=b^3*34313^2) : False := by
  apply PowerfulCofactorCharts.exclude 34313 1379109364 186 [(-18825,28688)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor34313Form88.verified
end Cofactor34313
