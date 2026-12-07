import Form4073x37
namespace Cofactor4073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5709896389) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4073^2) : False := by
  apply PowerfulCofactorCharts.exclude 4073 5709896389 64 [(-1335,3848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4073Form37.verified
end Cofactor4073
