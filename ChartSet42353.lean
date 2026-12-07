import LinearChartForms
import Form42353x113
import Form42353x143
namespace Cofactor42353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1198528545) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42353^2) : False := by
  apply PowerfulCofactorCharts.exclude 42353 1198528545 206 [(-16815,38872),(-1455,42328)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor42353Form113.verified
  · exact Cofactor42353Form143.verified
end Cofactor42353
