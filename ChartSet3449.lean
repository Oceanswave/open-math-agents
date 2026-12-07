import Form3449x40
namespace Cofactor3449
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 6379339346) (cop : x.Coprime y) (eq : x^4+y^4=b^3*3449^2) : False := by
  apply PowerfulCofactorCharts.exclude 3449 6379339346 59 [(-249,3440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor3449Form40.verified
end Cofactor3449
