import Form857x4
namespace Cofactor857
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 16140511236) (cop : x.Coprime y) (eq : x^4+y^4=b^3*857^2) : False := by
  apply PowerfulCofactorCharts.exclude 857 16140511236 30 [(-825,232)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor857Form4.verified
end Cofactor857
