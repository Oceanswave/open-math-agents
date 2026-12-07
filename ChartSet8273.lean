import Form8273x23
namespace Cofactor8273
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3560102359) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8273^2) : False := by
  apply PowerfulCofactorCharts.exclude 8273 3560102359 91 [(-7215,4048)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8273Form23.verified
end Cofactor8273
