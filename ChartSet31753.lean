import LinearChartForms
import Form31753x72
import Form31753x93
namespace Cofactor31753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1452272093) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31753^2) : False := by
  apply PowerfulCofactorCharts.exclude 31753 1452272093 179 [(-21385,23472),(-14455,28272)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor31753Form72.verified
  · exact Cofactor31753Form93.verified
end Cofactor31753
