import Form13033x37
namespace Cofactor13033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2629510469) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13033^2) : False := by
  apply PowerfulCofactorCharts.exclude 13033 2629510469 115 [(-10295,7992)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13033Form37.verified
end Cofactor13033
