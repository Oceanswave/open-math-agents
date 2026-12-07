import Form17593x13
import Form17593x77
namespace Cofactor17593
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2152837415) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17593^2) : False := by
  apply PowerfulCofactorCharts.exclude 17593 2152837415 133 [(-17255,3432),(-5735,16632)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor17593Form13.verified
  · exact Cofactor17593Form77.verified
end Cofactor17593
