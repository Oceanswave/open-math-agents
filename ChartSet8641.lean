import Form8641x60
namespace Cofactor8641
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3458293361) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8641^2) : False := by
  apply PowerfulCofactorCharts.exclude 8641 3458293361 93 [(-1441,8520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8641Form60.verified
end Cofactor8641
