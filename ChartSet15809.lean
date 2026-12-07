import LinearChartForms
import Form15809x80
namespace Cofactor15809
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2311895687) (cop : x.Coprime y) (eq : x^4+y^4=b^3*15809^2) : False := by
  apply PowerfulCofactorCharts.exclude 15809 2311895687 126 [(-3009,15520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor15809Form80.verified
end Cofactor15809
