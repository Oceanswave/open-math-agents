import LinearChartForms
import Form24641x71
import Form24641x100
namespace Cofactor24641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1719751176) (cop : x.Coprime y) (eq : x^4+y^4=b^3*24641^2) : False := by
  apply PowerfulCofactorCharts.exclude 24641 1719751176 157 [(-14559,19880),(-4641,24200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor24641Form71.verified
  · exact Cofactor24641Form100.verified
end Cofactor24641
