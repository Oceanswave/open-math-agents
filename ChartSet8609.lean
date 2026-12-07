import Form8609x47
namespace Cofactor8609
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 3466857805) (cop : x.Coprime y) (eq : x^4+y^4=b^3*8609^2) : False := by
  apply PowerfulCofactorCharts.exclude 8609 3466857805 93 [(-4191,7520)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor8609Form47.verified
end Cofactor8609
