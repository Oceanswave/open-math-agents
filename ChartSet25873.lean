import LinearChartForms
import Form25873x63
namespace Cofactor25873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1664715316) (cop : x.Coprime y) (eq : x^4+y^4=b^3*25873^2) : False := by
  apply PowerfulCofactorCharts.exclude 25873 1664715316 161 [(-17935,18648)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor25873Form63.verified
end Cofactor25873
