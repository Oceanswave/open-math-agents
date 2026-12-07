import Form2017x9
namespace Cofactor2017
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 9122220568) (cop : x.Coprime y) (eq : x^4+y^4=b^3*2017^2) : False := by
  apply PowerfulCofactorCharts.exclude 2017 9122220568 45 [(-1855,792)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor2017Form9.verified
end Cofactor2017
