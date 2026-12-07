import Form2953x12
namespace Cofactor2953
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7075039515) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2953^2) : False := by
  apply PowerfulCofactorCharts.exclude 2953 7075039515 55 [(-2665,1272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2953Form12.verified
end Cofactor2953
