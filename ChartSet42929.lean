import LinearChartForms
import Form42929x145
namespace Cofactor42929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1187783586) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42929^2) : False := by
  apply PowerfulCofactorCharts.exclude 42929 1187783586 208 [(-879,42920)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42929Form145.verified
end Cofactor42929
