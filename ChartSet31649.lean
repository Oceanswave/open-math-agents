import LinearChartForms
import Form31649x32
namespace Cofactor31649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1455451840) (cop : x.Coprime y) (eq : x^4+y^4=b^3*31649^2) : False := by
  apply PowerfulCofactorCharts.exclude 31649 1455451840 178 [(-29601,11200)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor31649Form32.verified
end Cofactor31649
