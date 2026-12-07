import LinearChartForms
import Form23993x107
namespace Cofactor23993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1750577995) (cop : x.Coprime y) (eq : x^4+y^4=b^3*23993^2) : False := by
  apply PowerfulCofactorCharts.exclude 23993 1750577995 155 [(-1095,23968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor23993Form107.verified
end Cofactor23993
