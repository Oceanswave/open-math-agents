import Form7457x41
namespace Cofactor7457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3815297480) (cop : x.Coprime y) (eq : x^4+y^4=b^3*7457^2) : False := by
  apply PowerfulCofactorCharts.exclude 7457 3815297480 87 [(-4095,6232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor7457Form41.verified
end Cofactor7457
