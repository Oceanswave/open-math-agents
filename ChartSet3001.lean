import Form3001x20
namespace Cofactor3001
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6999395019) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3001^2) : False := by
  apply PowerfulCofactorCharts.exclude 3001 6999395019 55 [(-2201,2040)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3001Form20.verified
end Cofactor3001
