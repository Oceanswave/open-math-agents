import Form1129x20
namespace Cofactor1129
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 13431005898) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1129^2) : False := by
  apply PowerfulCofactorCharts.exclude 1129 13431005898 34 [(-329,1080)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1129Form20.verified
end Cofactor1129
