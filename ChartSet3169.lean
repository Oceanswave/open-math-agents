import Form3169x12
namespace Cofactor3169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6749780888) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3169^2) : False := by
  apply PowerfulCofactorCharts.exclude 3169 6749780888 57 [(-2881,1320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3169Form12.verified
end Cofactor3169
