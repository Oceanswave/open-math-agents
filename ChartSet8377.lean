import Form8377x51
namespace Cofactor8377
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3530575399) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8377^2) : False := by
  apply PowerfulCofactorCharts.exclude 8377 3530575399 92 [(-3175,7752)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8377Form51.verified
end Cofactor8377
