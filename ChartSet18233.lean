import Form18233x43
namespace Cofactor18233
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2102159895) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18233^2) : False := by
  apply PowerfulCofactorCharts.exclude 18233 2102159895 136 [(-14535,11008)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18233Form43.verified
end Cofactor18233
