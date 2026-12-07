import Form2833x23
namespace Cofactor2833
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 7273444312) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2833^2) : False := by
  apply PowerfulCofactorCharts.exclude 2833 7273444312 54 [(-1775,2208)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2833Form23.verified
end Cofactor2833
