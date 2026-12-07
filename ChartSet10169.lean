import Form10169x13
namespace Cofactor10169
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3102551526) (cop : x.Coprime y) (eq : x^4+y^4=b^3*10169^2) : False := by
  apply PowerfulCofactorCharts.exclude 10169 3102551526 101 [(-9831,2600)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor10169Form13.verified
end Cofactor10169
