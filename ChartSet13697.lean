import Form13697x76
namespace Cofactor13697
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2543826754) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13697^2) : False := by
  apply PowerfulCofactorCharts.exclude 13697 2543826754 118 [(-2145,13528)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13697Form76.verified
end Cofactor13697
