import LinearChartForms
import Form29009x97
namespace Cofactor29009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1542467406) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29009^2) : False := by
  apply PowerfulCofactorCharts.exclude 29009 1542467406 171 [(-10191,27160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29009Form97.verified
end Cofactor29009
