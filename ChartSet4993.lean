import Form4993x32
namespace Cofactor4993
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4984980422) (cop : x.Coprime y) (eq : x^4+y^4=b^3*4993^2) : False := by
  apply PowerfulCofactorCharts.exclude 4993 4984980422 71 [(-2945,4032)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor4993Form32.verified
end Cofactor4993
