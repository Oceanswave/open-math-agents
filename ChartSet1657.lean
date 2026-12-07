import Form1657x19
namespace Cofactor1657
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10399748310) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1657^2) : False := by
  apply PowerfulCofactorCharts.exclude 1657 10399748310 41 [(-935,1368)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1657Form19.verified
end Cofactor1657
