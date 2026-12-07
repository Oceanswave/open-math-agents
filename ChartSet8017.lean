import Form8017x31
namespace Cofactor8017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3635492435) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8017^2) : False := by
  apply PowerfulCofactorCharts.exclude 8017 3635492435 90 [(-6095,5208)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8017Form31.verified
end Cofactor8017
