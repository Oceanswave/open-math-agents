import Form6841x21
namespace Cofactor6841
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4041024102) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6841^2) : False := by
  apply PowerfulCofactorCharts.exclude 6841 4041024102 83 [(-5959,3360)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6841Form21.verified
end Cofactor6841
