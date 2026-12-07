import LinearChartForms
import Form40993x113
namespace Cofactor40993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1224892661) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40993^2) : False := by
  apply PowerfulCofactorCharts.exclude 40993 1224892661 203 [(-15455,37968)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor40993Form113.verified
end Cofactor40993
