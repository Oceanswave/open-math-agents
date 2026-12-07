import LinearChartForms
import Form42577x31
namespace Cofactor42577
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1194321167) (cop : x.Coprime y) (eq : x^4+y^4=b^3*42577^2) : False := by
  apply PowerfulCofactorCharts.exclude 42577 1194321167 207 [(-40655,12648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor42577Form31.verified
end Cofactor42577
