import Form4297x24
namespace Cofactor4297
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5509695512) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4297^2) : False := by
  apply PowerfulCofactorCharts.exclude 4297 5509695512 66 [(-3145,2928)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4297Form24.verified
end Cofactor4297
