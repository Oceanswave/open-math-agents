import Form1601x1
namespace Cofactor1601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10640865321) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1601^2) : False := by
  apply PowerfulCofactorCharts.exclude 1601 10640865321 41 [(-1599,80)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1601Form1.verified
end Cofactor1601
