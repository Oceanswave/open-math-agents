import Form17033x67
namespace Cofactor17033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2199768962) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17033^2) : False := by
  apply PowerfulCofactorCharts.exclude 17033 2199768962 131 [(-8055,15008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17033Form67.verified
end Cofactor17033
