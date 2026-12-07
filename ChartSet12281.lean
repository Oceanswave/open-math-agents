import Form12281x20
namespace Cofactor12281
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2735785311) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12281^2) : False := by
  apply PowerfulCofactorCharts.exclude 12281 2735785311 111 [(-11481,4360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12281Form20.verified
end Cofactor12281
