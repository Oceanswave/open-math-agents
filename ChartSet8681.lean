import Form8681x20
namespace Cofactor8681
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3447661853) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8681^2) : False := by
  apply PowerfulCofactorCharts.exclude 8681 3447661853 94 [(-7881,3640)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8681Form20.verified
end Cofactor8681
