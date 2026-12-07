import Form17401x45
namespace Cofactor17401
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2168644489) (cop : x.Coprime y) (eq : x^4+y^4=b^3*17401^2) : False := by
  apply PowerfulCofactorCharts.exclude 17401 2168644489 132 [(-13351,11160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor17401Form45.verified
end Cofactor17401
