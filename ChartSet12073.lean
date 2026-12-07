import Form12073x72
namespace Cofactor12073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2767118135) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12073^2) : False := by
  apply PowerfulCofactorCharts.exclude 12073 2767118135 110 [(-1705,11952)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12073Form72.verified
end Cofactor12073
