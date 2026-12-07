import Form13049x40
namespace Cofactor13049
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2627360584) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13049^2) : False := by
  apply PowerfulCofactorCharts.exclude 13049 2627360584 115 [(-9849,8560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13049Form40.verified
end Cofactor13049
