import LinearChartForms
import Form31873x92
namespace Cofactor31873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1448624655) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31873^2) : False := by
  apply PowerfulCofactorCharts.exclude 31873 1448624655 179 [(-14945,28152)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31873Form92.verified
end Cofactor31873
