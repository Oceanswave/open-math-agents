import Form1009x15
namespace Cofactor1009
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 14475838312) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1009^2) : False := by
  apply PowerfulCofactorCharts.exclude 1009 14475838312 32 [(-559,840)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1009Form15.verified
end Cofactor1009
