import Form5641x4
namespace Cofactor5641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4595510555) (cop : x.Coprime y) (eq : x^4+y^4=b^3*5641^2) : False := by
  apply PowerfulCofactorCharts.exclude 5641 4595510555 76 [(-5609,600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor5641Form4.verified
end Cofactor5641
