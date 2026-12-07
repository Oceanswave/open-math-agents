import Form2729x5
namespace Cofactor2729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7457080144) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2729^2) : False := by
  apply PowerfulCofactorCharts.exclude 2729 7457080144 53 [(-2679,520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2729Form5.verified
end Cofactor2729
