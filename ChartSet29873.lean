import LinearChartForms
import Form29873x17
namespace Cofactor29873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1512580887) (cop : x.Coprime y) (eq : x^4+y^4=b^3*29873^2) : False := by
  apply PowerfulCofactorCharts.exclude 29873 1512580887 173 [(-29295,5848)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor29873Form17.verified
end Cofactor29873
