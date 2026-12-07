import Form1993x12
namespace Cofactor1993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9195308451) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1993^2) : False := by
  apply PowerfulCofactorCharts.exclude 1993 9195308451 45 [(-1705,1032)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1993Form12.verified
end Cofactor1993
