import Form4721x25
namespace Cofactor4721
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5174660170) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4721^2) : False := by
  apply PowerfulCofactorCharts.exclude 4721 5174660170 69 [(-3471,3200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4721Form25.verified
end Cofactor4721
