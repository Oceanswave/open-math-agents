import Form3833x32
namespace Cofactor3833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5945822702) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3833^2) : False := by
  apply PowerfulCofactorCharts.exclude 3833 5945822702 62 [(-1785,3392)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3833Form32.verified
end Cofactor3833
