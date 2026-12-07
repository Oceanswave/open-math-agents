import LinearChartForms
import Form31817x29
namespace Cofactor31817
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1450323940) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31817^2) : False := by
  apply PowerfulCofactorCharts.exclude 31817 1450323940 179 [(-30135,10208)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31817Form29.verified
end Cofactor31817
