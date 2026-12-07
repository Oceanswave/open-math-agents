import Form12409x72
namespace Cofactor12409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2716939564) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12409^2) : False := by
  apply PowerfulCofactorCharts.exclude 12409 2716939564 112 [(-2041,12240)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12409Form72.verified
end Cofactor12409
