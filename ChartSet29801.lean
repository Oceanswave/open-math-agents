import LinearChartForms
import Form29801x76
import Form29801x101
namespace Cofactor29801
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1515016197) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29801^2) : False := by
  apply PowerfulCofactorCharts.exclude 29801 1515016197 173 [(-18249,23560),(-9399,28280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor29801Form76.verified
  · exact Cofactor29801Form101.verified
end Cofactor29801
