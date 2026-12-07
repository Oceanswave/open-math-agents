import LinearChartForms
import Form44489x35
import Form44489x67
namespace Cofactor44489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1159852434) (cop : x.Coprime y) (eq : x^4+y^4=b^3*44489^2) : False := by
  apply PowerfulCofactorCharts.exclude 44489 1159852434 211 [(-42039,14560),(-35511,26800)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor44489Form35.verified
  · exact Cofactor44489Form67.verified
end Cofactor44489
