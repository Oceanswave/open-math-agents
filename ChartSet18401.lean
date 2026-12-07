import LinearChartForms
import Form18401x55
namespace Cofactor18401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2089345285) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18401^2) : False := by
  apply PowerfulCofactorCharts.exclude 18401 2089345285 136 [(-12351,13640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18401Form55.verified
end Cofactor18401
