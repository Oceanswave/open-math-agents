import Form13729x52
namespace Cofactor13729
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2539872394) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13729^2) : False := by
  apply PowerfulCofactorCharts.exclude 13729 2539872394 118 [(-8321,10920)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13729Form52.verified
end Cofactor13729
