import Form1033x3
namespace Cofactor1033
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 14250746677) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1033^2) : False := by
  apply PowerfulCofactorCharts.exclude 1033 14250746677 33 [(-1015,192)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1033Form3.verified
end Cofactor1033
