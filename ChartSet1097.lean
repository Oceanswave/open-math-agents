import Form1097x16
namespace Cofactor1097
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 13690944693) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1097^2) : False := by
  apply PowerfulCofactorCharts.exclude 1097 13690944693 34 [(-585,928)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1097Form16.verified
end Cofactor1097
