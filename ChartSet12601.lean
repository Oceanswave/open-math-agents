import Form12601x51
namespace Cofactor12601
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 2689270534) (cop : x.Coprime y) (eq : x^4+y^4=b^3*12601^2) : False := by
  apply PowerfulCofactorCharts.exclude 12601 2689270534 113 [(-7399,10200)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor12601Form51.verified
end Cofactor12601
