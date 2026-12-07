import Form7489x33
namespace Cofactor7489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3804421383) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7489^2) : False := by
  apply PowerfulCofactorCharts.exclude 7489 3804421383 87 [(-5311,5280)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7489Form33.verified
end Cofactor7489
