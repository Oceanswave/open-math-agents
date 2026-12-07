import LinearChartForms
import Form42649x68
namespace Cofactor42649
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1192976620) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42649^2) : False := by
  apply PowerfulCofactorCharts.exclude 42649 1192976620 207 [(-33401,26520)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42649Form68.verified
end Cofactor42649
