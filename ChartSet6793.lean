import Form6793x48
namespace Cofactor6793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4060037934) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6793^2) : False := by
  apply PowerfulCofactorCharts.exclude 6793 4060037934 83 [(-2185,6432)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6793Form48.verified
end Cofactor6793
