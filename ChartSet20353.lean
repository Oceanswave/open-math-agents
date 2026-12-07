import LinearChartForms
import Form20353x63
namespace Cofactor20353
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 1953524576) (cop : x.Coprime y) (eq : x^4+y^4=b^3*20353^2) : False := by
  apply PowerfulCofactorCharts.exclude 20353 1953524576 143 [(-12415,16128)] (by decide) (PowerfulCofactorCharts.exhaust_rows (by decide +kernel)) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor20353Form63.verified
end Cofactor20353
