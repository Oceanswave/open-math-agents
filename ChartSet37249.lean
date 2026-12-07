import LinearChartForms
import Form37249x95
namespace Cofactor37249
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1305653956) (cop : x.Coprime y) (eq : x^4+y^4=b^3*37249^2) : False := by
  apply PowerfulCofactorCharts.exclude 37249 1305653956 194 [(-19199,31920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor37249Form95.verified
end Cofactor37249
