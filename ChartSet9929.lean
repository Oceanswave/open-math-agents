import Form9929x52
namespace Cofactor9929
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3152348041) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9929^2) : False := by
  apply PowerfulCofactorCharts.exclude 9929 3152348041 100 [(-4521,8840)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9929Form52.verified
end Cofactor9929
