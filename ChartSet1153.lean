import Form1153x8
namespace Cofactor1153
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 13243973291) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1153^2) : False := by
  apply PowerfulCofactorCharts.exclude 1153 13243973291 34 [(-1025,528)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1153Form8.verified
end Cofactor1153
