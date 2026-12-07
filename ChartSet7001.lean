import Form7001x35
namespace Cofactor7001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3979218460) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7001^2) : False := by
  apply PowerfulCofactorCharts.exclude 7001 3979218460 84 [(-4551,5320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7001Form35.verified
end Cofactor7001
