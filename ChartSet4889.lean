import Form4889x20
namespace Cofactor4889
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 5055426604) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4889^2) : False := by
  apply PowerfulCofactorCharts.exclude 4889 5055426604 70 [(-4089,2680)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4889Form20.verified
end Cofactor4889
