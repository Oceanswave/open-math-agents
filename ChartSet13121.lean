import Form13121x64
namespace Cofactor13121
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2617740210) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13121^2) : False := by
  apply PowerfulCofactorCharts.exclude 13121 2617740210 115 [(-4929,12160)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13121Form64.verified
end Cofactor13121
