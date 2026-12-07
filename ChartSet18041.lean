import Form18041x85
namespace Cofactor18041
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2117048285) (cop : x.Coprime y) (eq : x^4+y^4=b^3*18041^2) : False := by
  apply PowerfulCofactorCharts.exclude 18041 2117048285 135 [(-3591,17680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor18041Form85.verified
end Cofactor18041
