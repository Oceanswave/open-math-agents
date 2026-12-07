import ExcForm1289x8
namespace Cofactor1289
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 12295208265) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1289^2) : False := by
  apply PowerfulCofactorCharts.exclude 1289 12295208265 36 [(-1161,560)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1289Form8.verified
end Cofactor1289
