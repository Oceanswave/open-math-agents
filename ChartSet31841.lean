import LinearChartForms
import Form31841x79
import Form31841x104
namespace Cofactor31841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1449595065) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31841^2) : False := by
  apply PowerfulCofactorCharts.exclude 31841 1449595065 179 [(-19359,25280),(-10209,30160)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31841Form79.verified
  · exact Cofactor31841Form104.verified
end Cofactor31841
