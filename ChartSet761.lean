import Form761x19
namespace Cofactor761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 17470877955) (cop : x.Coprime y) (eq : x^4+y^4=b^3*761^2) : False := by
  apply PowerfulCofactorCharts.exclude 761 17470877955 28 [(-39,760)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor761Form19.verified
end Cofactor761
