import Form4673x7
namespace Cofactor4673
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5210035075) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4673^2) : False := by
  apply PowerfulCofactorCharts.exclude 4673 5210035075 69 [(-4575,952)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4673Form7.verified
end Cofactor4673
