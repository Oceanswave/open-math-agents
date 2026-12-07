import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r301 : Row := ⟨u17,u41,u241⟩
private def part301x0 := (r301.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x0 : part301x0.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x8 := (r301.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x8 : part301x8.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x16 := (r301.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x16 : part301x16.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x24 := (r301.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x24 : part301x24.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x32 := (r301.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x32 : part301x32.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x40 := (r301.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x40 : part301x40.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x48 := (r301.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x48 : part301x48.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
private def part301x56 := (r301.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok301x56 : part301x56.any (checkSlope r301.D (searchTree r301.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks301 : r301.triple.rs=part301x0 ++ part301x8 ++ part301x16 ++ part301x24 ++ part301x32 ++ part301x40 ++ part301x48 ++ part301x56 := by decide +kernel
private theorem pass301 : r301.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r301.triple.rs.any (checkSlope r301.D (searchTree r301.D))))=true
  rw [blocks301]
  simp only [List.any_append,ok301x0,ok301x8,ok301x16,ok301x24,ok301x32,ok301x40,ok301x48,ok301x56,Bool.or_self,Bool.not_false]
def r302 : Row := ⟨u17,u41,u233⟩
private def part302x0 := (r302.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x0 : part302x0.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x8 := (r302.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x8 : part302x8.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x16 := (r302.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x16 : part302x16.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x24 := (r302.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x24 : part302x24.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x32 := (r302.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x32 : part302x32.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x40 := (r302.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x40 : part302x40.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x48 := (r302.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x48 : part302x48.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
private def part302x56 := (r302.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok302x56 : part302x56.any (checkSlope r302.D (searchTree r302.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks302 : r302.triple.rs=part302x0 ++ part302x8 ++ part302x16 ++ part302x24 ++ part302x32 ++ part302x40 ++ part302x48 ++ part302x56 := by decide +kernel
private theorem pass302 : r302.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r302.triple.rs.any (checkSlope r302.D (searchTree r302.D))))=true
  rw [blocks302]
  simp only [List.any_append,ok302x0,ok302x8,ok302x16,ok302x24,ok302x32,ok302x40,ok302x48,ok302x56,Bool.or_self,Bool.not_false]
def r303 : Row := ⟨u17,u89,u97⟩
private def part303x0 := (r303.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x0 : part303x0.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x8 := (r303.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x8 : part303x8.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x16 := (r303.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x16 : part303x16.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x24 := (r303.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x24 : part303x24.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x32 := (r303.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x32 : part303x32.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x40 := (r303.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x40 : part303x40.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x48 := (r303.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x48 : part303x48.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
private def part303x56 := (r303.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok303x56 : part303x56.any (checkSlope r303.D (searchTree r303.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks303 : r303.triple.rs=part303x0 ++ part303x8 ++ part303x16 ++ part303x24 ++ part303x32 ++ part303x40 ++ part303x48 ++ part303x56 := by decide +kernel
private theorem pass303 : r303.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r303.triple.rs.any (checkSlope r303.D (searchTree r303.D))))=true
  rw [blocks303]
  simp only [List.any_append,ok303x0,ok303x8,ok303x16,ok303x24,ok303x32,ok303x40,ok303x48,ok303x56,Bool.or_self,Bool.not_false]
def rows301 : List Row := [r301,r302,r303]
theorem all301 : ∀ d ∈ rows301.map Row.D, Goal d := listed (by simp [rows301,pass301,pass302,pass303])
end PowerfulEuclid.Cube
