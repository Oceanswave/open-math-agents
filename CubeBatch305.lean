import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r305 : Row := ⟨u17,u41,u193⟩
private def part305x0 := (r305.triple.rs.drop 0).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x0 : part305x0.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x4 := (r305.triple.rs.drop 4).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x4 : part305x4.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x8 := (r305.triple.rs.drop 8).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x8 : part305x8.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x12 := (r305.triple.rs.drop 12).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x12 : part305x12.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x16 := (r305.triple.rs.drop 16).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x16 : part305x16.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x20 := (r305.triple.rs.drop 20).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x20 : part305x20.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x24 := (r305.triple.rs.drop 24).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x24 : part305x24.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x28 := (r305.triple.rs.drop 28).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x28 : part305x28.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x32 := (r305.triple.rs.drop 32).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x32 : part305x32.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x36 := (r305.triple.rs.drop 36).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x36 : part305x36.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x40 := (r305.triple.rs.drop 40).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x40 : part305x40.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x44 := (r305.triple.rs.drop 44).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x44 : part305x44.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x48 := (r305.triple.rs.drop 48).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x48 : part305x48.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x52 := (r305.triple.rs.drop 52).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x52 : part305x52.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x56 := (r305.triple.rs.drop 56).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x56 : part305x56.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
private def part305x60 := (r305.triple.rs.drop 60).take 4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok305x60 : part305x60.any (checkSlope r305.D (searchTree r305.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks305 : r305.triple.rs=part305x0 ++ part305x4 ++ part305x8 ++ part305x12 ++ part305x16 ++ part305x20 ++ part305x24 ++ part305x28 ++ part305x32 ++ part305x36 ++ part305x40 ++ part305x44 ++ part305x48 ++ part305x52 ++ part305x56 ++ part305x60 := by decide +kernel
private theorem pass305 : r305.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r305.triple.rs.any (checkSlope r305.D (searchTree r305.D))))=true
  rw [blocks305]
  simp only [List.any_append,ok305x0,ok305x4,ok305x8,ok305x12,ok305x16,ok305x20,ok305x24,ok305x28,ok305x32,ok305x36,ok305x40,ok305x44,ok305x48,ok305x52,ok305x56,ok305x60,Bool.or_self,Bool.not_false]
def rows305 : List Row := [r305]
theorem all305 : ∀ d ∈ rows305.map Row.D, Goal d := listed (by simp [rows305,pass305])
end PowerfulEuclid.Cube
