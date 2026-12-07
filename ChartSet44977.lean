import LinearChartForms
import Form44977x36
import Form44977x81
namespace Cofactor44977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1151447598) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44977^2) : False := by
  apply PowerfulCofactorCharts.exclude 44977 1151447598 213 [(-42385,15048),(-31855,31752)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44977Form36.verified
  · exact Cofactor44977Form81.verified
end Cofactor44977
