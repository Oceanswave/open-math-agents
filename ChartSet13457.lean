import Form13457x1
namespace Cofactor13457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2573982952) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13457^2) : False := by
  apply PowerfulCofactorCharts.exclude 13457 2573982952 117 [(-13455,232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13457Form1.verified
end Cofactor13457
