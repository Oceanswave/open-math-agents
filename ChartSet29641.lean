import LinearChartForms
import Form29641x20
namespace Cofactor29641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1520463270) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29641^2) : False := by
  apply PowerfulCofactorCharts.exclude 29641 1520463270 173 [(-28841,6840)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29641Form20.verified
end Cofactor29641
