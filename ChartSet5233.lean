import Form5233x7
namespace Cofactor5233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4831374223) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5233^2) : False := by
  apply PowerfulCofactorCharts.exclude 5233 4831374223 73 [(-5135,1008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5233Form7.verified
end Cofactor5233
