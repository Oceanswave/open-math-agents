import Form8161x40
namespace Cofactor8161
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3592600416) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8161^2) : False := by
  apply PowerfulCofactorCharts.exclude 8161 3592600416 91 [(-4961,6480)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8161Form40.verified
end Cofactor8161
