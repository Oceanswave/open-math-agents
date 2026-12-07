import Form13313x52
namespace Cofactor13313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2592510633) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13313^2) : False := by
  apply PowerfulCofactorCharts.exclude 13313 2592510633 116 [(-7905,10712)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13313Form52.verified
end Cofactor13313
