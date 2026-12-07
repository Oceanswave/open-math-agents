import LinearChartForms
import Form31769x88
namespace Cofactor31769
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1451784442) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31769^2) : False := by
  apply PowerfulCofactorCharts.exclude 31769 1451784442 179 [(-16281,27280)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31769Form88.verified
end Cofactor31769
