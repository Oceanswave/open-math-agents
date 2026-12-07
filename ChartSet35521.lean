import LinearChartForms
import Form35521x36
namespace Cofactor35521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1347662194) (cop : x.Coprime y) (eq : x^4+y^4=b^3*35521^2) : False := by
  apply PowerfulCofactorCharts.exclude 35521 1347662194 189 [(-32929,13320)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor35521Form36.verified
end Cofactor35521
