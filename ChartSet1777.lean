import Form1777x16
namespace Cofactor1777
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9926120640) (cop : x.Coprime y) (eq : x^4+y^4=b^3*1777^2) : False := by
  apply PowerfulCofactorCharts.exclude 1777 9926120640 43 [(-1265,1248)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor1777Form16.verified
end Cofactor1777
