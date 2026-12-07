import Form1409x25
namespace Cofactor1409
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 11586808760) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1409^2) : False := by
  apply PowerfulCofactorCharts.exclude 1409 11586808760 38 [(-159,1400)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1409Form25.verified
end Cofactor1409
