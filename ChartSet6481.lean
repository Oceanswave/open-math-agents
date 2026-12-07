import Form6481x9
namespace Cofactor6481
set_option maxRecDepth 32000 in
set_option maxHeartbeats 9000000 in
theorem excluded {b x y : ℕ} (bound : b ≤ 4189316318) (cop : x.Coprime y) (eq : x^4+y^4=b^3*6481^2) : False := by
  apply PowerfulCofactorCharts.exclude 6481 4189316318 81 [(-6319,1440)] (by decide) (by decide +kernel) _ bound cop eq
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · exact Cofactor6481Form9.verified
end Cofactor6481
