import LinearChartForms
import Form15641x4
namespace Cofactor15641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2328420908) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15641^2) : False := by
  apply PowerfulCofactorCharts.exclude 15641 2328420908 126 [(-15609,1000)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15641Form4.verified
end Cofactor15641
