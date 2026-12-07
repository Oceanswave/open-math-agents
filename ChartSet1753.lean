import Form1753x27
namespace Cofactor1753
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 10016512954) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1753^2) : False := by
  apply PowerfulCofactorCharts.exclude 1753 10016512954 42 [(-295,1728)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1753Form27.verified
end Cofactor1753
