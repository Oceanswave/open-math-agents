import Form6857x56
namespace Cofactor6857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4034735487) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6857^2) : False := by
  apply PowerfulCofactorCharts.exclude 6857 4034735487 83 [(-585,6832)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6857Form56.verified
end Cofactor6857
