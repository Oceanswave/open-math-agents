import Form3313x8
namespace Cofactor3313
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6552749166) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3313^2) : False := by
  apply PowerfulCofactorCharts.exclude 3313 6552749166 58 [(-3185,912)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3313Form8.verified
end Cofactor3313
