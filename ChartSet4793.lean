import Form4793x13
namespace Cofactor4793
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5122707376) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4793^2) : False := by
  apply PowerfulCofactorCharts.exclude 4793 5122707376 70 [(-4455,1768)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4793Form13.verified
end Cofactor4793
