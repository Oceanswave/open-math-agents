import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r304 : Row := ⟨u17,u73,u113⟩
private def part304x0 := (r304.triple.rs.drop 0).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x0 : part304x0.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x4 := (r304.triple.rs.drop 4).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x4 : part304x4.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x8 := (r304.triple.rs.drop 8).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x8 : part304x8.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x12 := (r304.triple.rs.drop 12).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x12 : part304x12.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x16 := (r304.triple.rs.drop 16).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x16 : part304x16.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x20 := (r304.triple.rs.drop 20).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x20 : part304x20.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x24 := (r304.triple.rs.drop 24).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x24 : part304x24.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x28 := (r304.triple.rs.drop 28).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x28 : part304x28.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x32 := (r304.triple.rs.drop 32).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x32 : part304x32.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x36 := (r304.triple.rs.drop 36).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x36 : part304x36.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x40 := (r304.triple.rs.drop 40).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x40 : part304x40.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x44 := (r304.triple.rs.drop 44).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x44 : part304x44.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x48 := (r304.triple.rs.drop 48).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x48 : part304x48.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x52 := (r304.triple.rs.drop 52).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x52 : part304x52.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x56 := (r304.triple.rs.drop 56).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x56 : part304x56.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
private def part304x60 := (r304.triple.rs.drop 60).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok304x60 : part304x60.any (checkSlope r304.D (searchTree r304.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks304 : r304.triple.rs=part304x0 ++ part304x4 ++ part304x8 ++ part304x12 ++ part304x16 ++ part304x20 ++ part304x24 ++ part304x28 ++ part304x32 ++ part304x36 ++ part304x40 ++ part304x44 ++ part304x48 ++ part304x52 ++ part304x56 ++ part304x60 := by decide +kernel
private theorem pass304 : r304.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r304.triple.rs.any (checkSlope r304.D (searchTree r304.D))))=true
  rw [blocks304]
  simp only [List.any_append,ok304x0,ok304x4,ok304x8,ok304x12,ok304x16,ok304x20,ok304x24,ok304x28,ok304x32,ok304x36,ok304x40,ok304x44,ok304x48,ok304x52,ok304x56,ok304x60,Bool.or_self,Bool.not_false]
def rows304 : List Row := [r304]
theorem all304 : ∀ d ∈ rows304.map Row.D, Goal d := listed (by simp [rows304,pass304])
end PowerfulEuclid.Cube
