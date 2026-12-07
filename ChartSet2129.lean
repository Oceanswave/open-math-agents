import Form2129x23
namespace Cofactor2129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 8799420261) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2129^2) : False := by
  apply PowerfulCofactorCharts.exclude 2129 8799420261 47 [(-1071,1840)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2129Form23.verified
end Cofactor2129
