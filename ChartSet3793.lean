import Form3793x33
namespace Cofactor3793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5987551648) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3793^2) : False := by
  apply PowerfulCofactorCharts.exclude 3793 5987551648 62 [(-1615,3432)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3793Form33.verified
end Cofactor3793
