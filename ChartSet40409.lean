import LinearChartForms
import Form40409x40
import Form40409x128
namespace Cofactor40409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1236666033) (cop : x.Coprime y) (eq : x^4+y^4=b^3*40409^2) : False := by
  apply PowerfulCofactorCharts.exclude 40409 1236666033 202 [(-37209,15760),(-7641,39680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor40409Form40.verified
  · exact Cofactor40409Form128.verified
end Cofactor40409
