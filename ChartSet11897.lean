import Form11897x4
namespace Cofactor11897
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2794341796) (cop : x.Coprime y) (eq : x^4+y^4=b^3*11897^2) : False := by
  apply PowerfulCofactorCharts.exclude 11897 2794341796 110 [(-11865,872)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor11897Form4.verified
end Cofactor11897
