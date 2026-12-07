import Form9209x53
namespace Cofactor9209
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3314587735) (cop : x.Coprime y) (eq : x^4+y^4=b^3*9209^2) : False := by
  apply PowerfulCofactorCharts.exclude 9209 3314587735 96 [(-3591,8480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor9209Form53.verified
end Cofactor9209
