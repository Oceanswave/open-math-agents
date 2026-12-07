import Form13873x47
namespace Cofactor13873
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2522266142) (cop : x.Coprime y) (eq : x^4+y^4=b^3*13873^2) : False := by
  apply PowerfulCofactorCharts.exclude 13873 2522266142 118 [(-9455,10152)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor13873Form47.verified
end Cofactor13873
