import LinearChartForms
import Form21529x80
namespace Cofactor21529
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1881721134) (cop : x.Coprime y) (eq : x^4+y^4=b^3*21529^2) : False := by
  apply PowerfulCofactorCharts.exclude 21529 1881721134 147 [(-8729,19680)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor21529Form80.verified
end Cofactor21529
