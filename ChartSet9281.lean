import Form9281x16
namespace Cofactor9281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3297422922) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9281^2) : False := by
  apply PowerfulCofactorCharts.exclude 9281 3297422922 97 [(-8769,3040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9281Form16.verified
end Cofactor9281
