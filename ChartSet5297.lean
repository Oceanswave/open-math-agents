import Form5297x16
namespace Cofactor5297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4792379324) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5297^2) : False := by
  apply PowerfulCofactorCharts.exclude 5297 4792379324 73 [(-4785,2272)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5297Form16.verified
end Cofactor5297
