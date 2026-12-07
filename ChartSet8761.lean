import Form8761x56
namespace Cofactor8761
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3426641846) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8761^2) : False := by
  apply PowerfulCofactorCharts.exclude 8761 3426641846 94 [(-2489,8400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8761Form56.verified
end Cofactor8761
