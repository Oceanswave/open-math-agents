import Form9161x44
namespace Cofactor9161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3326155730) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9161^2) : False := by
  apply PowerfulCofactorCharts.exclude 9161 3326155730 96 [(-5289,7480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9161Form44.verified
end Cofactor9161
