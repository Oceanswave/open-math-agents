import Form4481x16
namespace Cofactor4481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5357816949) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4481^2) : False := by
  apply PowerfulCofactorCharts.exclude 4481 5357816949 67 [(-3969,2080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4481Form16.verified
end Cofactor4481
