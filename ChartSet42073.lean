import LinearChartForms
import Form42073x132
namespace Cofactor42073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1203840216) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42073^2) : False := by
  apply PowerfulCofactorCharts.exclude 42073 1203840216 206 [(-7225,41448)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42073Form132.verified
end Cofactor42073
