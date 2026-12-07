import Form5281x41
namespace Cofactor5281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4802054184) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5281^2) : False := by
  apply PowerfulCofactorCharts.exclude 5281 4802054184 73 [(-1919,4920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5281Form41.verified
end Cofactor5281
