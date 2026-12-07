import LinearChartForms
import Form45313x132
import Form45313x148
namespace Cofactor45313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1145748481) (cop : x.Coprime y) (eq : x^4+y^4=b^3*45313^2) : False := by
  apply PowerfulCofactorCharts.exclude 45313 1145748481 213 [(-10465,44088),(-1505,45288)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor45313Form132.verified
  · exact Cofactor45313Form148.verified
end Cofactor45313
