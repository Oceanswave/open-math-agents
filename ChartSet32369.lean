import LinearChartForms
import Form32369x113
namespace Cofactor32369
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1433788125) (cop : x.Coprime y) (eq : x^4+y^4=b^3*32369^2) : False := by
  apply PowerfulCofactorCharts.exclude 32369 1433788125 180 [(-6831,31640)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor32369Form113.verified
end Cofactor32369
