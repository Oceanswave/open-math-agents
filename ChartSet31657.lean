import LinearChartForms
import Form31657x69
namespace Cofactor31657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1455206626) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31657^2) : False := by
  apply PowerfulCofactorCharts.exclude 31657 1455206626 178 [(-22135,22632)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31657Form69.verified
end Cofactor31657
