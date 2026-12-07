import LinearChartForms
import Form14977x39
import Form14977x84
namespace Cofactor14977
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2396741971) (cop : x.Coprime y) (eq : x^4+y^4=b^3*14977^2) : False := by
  apply PowerfulCofactorCharts.exclude 14977 2396741971 123 [(-11935,9048),(-865,14952)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor14977Form39.verified
  · exact Cofactor14977Form84.verified
end Cofactor14977
