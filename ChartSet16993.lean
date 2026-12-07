import Form16993x73
namespace Cofactor16993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2203219649) (cop : x.Coprime y) (eq : x^4+y^4=b^3*16993^2) : False := by
  apply PowerfulCofactorCharts.exclude 16993 2203219649 131 [(-6335,15768)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor16993Form73.verified
end Cofactor16993
