import Form8209x55
namespace Cofactor8209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3578582199) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8209^2) : False := by
  apply PowerfulCofactorCharts.exclude 8209 3578582199 91 [(-2159,7920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8209Form55.verified
end Cofactor8209
