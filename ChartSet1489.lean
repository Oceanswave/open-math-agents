import Form1489x20
namespace Cofactor1489
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11167981930) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1489^2) : False := by
  apply PowerfulCofactorCharts.exclude 1489 11167981930 39 [(-689,1320)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1489Form20.verified
end Cofactor1489
