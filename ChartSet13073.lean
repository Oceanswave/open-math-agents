import Form13073x23
import Form13073x73
namespace Cofactor13073
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2624143982) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13073^2) : False := by
  apply PowerfulCofactorCharts.exclude 13073 2624143982 115 [(-12015,5152),(-2415,12848)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Cofactor13073Form23.verified
  · exact Cofactor13073Form73.verified
end Cofactor13073
