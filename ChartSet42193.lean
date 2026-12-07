import LinearChartForms
import Form42193x73
namespace Cofactor42193
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1201556592) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42193^2) : False := by
  apply PowerfulCofactorCharts.exclude 42193 1201556592 206 [(-31535,28032)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42193Form73.verified
end Cofactor42193
