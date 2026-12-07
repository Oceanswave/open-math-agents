import Form8521x36
namespace Cofactor8521
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3490686053) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8521^2) : False := by
  apply PowerfulCofactorCharts.exclude 8521 3490686053 93 [(-5929,6120)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8521Form36.verified
end Cofactor8521
