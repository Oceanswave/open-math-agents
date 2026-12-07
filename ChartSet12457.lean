import Form12457x24
namespace Cofactor12457
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2709955700) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12457^2) : False := by
  apply PowerfulCofactorCharts.exclude 12457 2709955700 112 [(-11305,5232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12457Form24.verified
end Cofactor12457
