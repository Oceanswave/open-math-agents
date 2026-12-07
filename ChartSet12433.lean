import Form12433x63
namespace Cofactor12433
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2713442014) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12433^2) : False := by
  apply PowerfulCofactorCharts.exclude 12433 2713442014 112 [(-4495,11592)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12433Form63.verified
end Cofactor12433
