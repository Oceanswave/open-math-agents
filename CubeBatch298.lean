import CubeReady
import CubeRoots
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three
def r298 : Row := ⟨u17,u41,u257⟩
private def part298x0 := (r298.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x0 : part298x0.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x8 := (r298.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x8 : part298x8.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x16 := (r298.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x16 : part298x16.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x24 := (r298.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x24 : part298x24.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x32 := (r298.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x32 : part298x32.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x40 := (r298.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x40 : part298x40.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x48 := (r298.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x48 : part298x48.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
private def part298x56 := (r298.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok298x56 : part298x56.any (checkSlope r298.D (searchTree r298.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks298 : r298.triple.rs=part298x0 ++ part298x8 ++ part298x16 ++ part298x24 ++ part298x32 ++ part298x40 ++ part298x48 ++ part298x56 := by decide +kernel
private theorem pass298 : r298.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r298.triple.rs.any (checkSlope r298.D (searchTree r298.D))))=true
  rw [blocks298]
  simp only [List.any_append,ok298x0,ok298x8,ok298x16,ok298x24,ok298x32,ok298x40,ok298x48,ok298x56,Bool.or_self,Bool.not_false]
def r299 : Row := ⟨u17,u89,u113⟩
private def part299x0 := (r299.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x0 : part299x0.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x8 := (r299.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x8 : part299x8.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x16 := (r299.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x16 : part299x16.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x24 := (r299.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x24 : part299x24.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x32 := (r299.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x32 : part299x32.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x40 := (r299.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x40 : part299x40.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x48 := (r299.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x48 : part299x48.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
private def part299x56 := (r299.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok299x56 : part299x56.any (checkSlope r299.D (searchTree r299.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks299 : r299.triple.rs=part299x0 ++ part299x8 ++ part299x16 ++ part299x24 ++ part299x32 ++ part299x40 ++ part299x48 ++ part299x56 := by decide +kernel
private theorem pass299 : r299.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r299.triple.rs.any (checkSlope r299.D (searchTree r299.D))))=true
  rw [blocks299]
  simp only [List.any_append,ok299x0,ok299x8,ok299x16,ok299x24,ok299x32,ok299x40,ok299x48,ok299x56,Bool.or_self,Bool.not_false]
def r300 : Row := ⟨u17,u73,u137⟩
private def part300x0 := (r300.triple.rs.drop 0).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x0 : part300x0.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x8 := (r300.triple.rs.drop 8).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x8 : part300x8.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x16 := (r300.triple.rs.drop 16).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x16 : part300x16.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x24 := (r300.triple.rs.drop 24).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x24 : part300x24.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x32 := (r300.triple.rs.drop 32).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x32 : part300x32.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x40 := (r300.triple.rs.drop 40).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x40 : part300x40.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x48 := (r300.triple.rs.drop 48).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x48 : part300x48.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
private def part300x56 := (r300.triple.rs.drop 56).take 8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
private def ok300x56 : part300x56.any (checkSlope r300.D (searchTree r300.D))=false := by decide +kernel
set_option maxRecDepth 24000 in
private def blocks300 : r300.triple.rs=part300x0 ++ part300x8 ++ part300x16 ++ part300x24 ++ part300x32 ++ part300x40 ++ part300x48 ++ part300x56 := by decide +kernel
private theorem pass300 : r300.test=true := by
  unfold Row.test
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (!(r300.triple.rs.any (checkSlope r300.D (searchTree r300.D))))=true
  rw [blocks300]
  simp only [List.any_append,ok300x0,ok300x8,ok300x16,ok300x24,ok300x32,ok300x40,ok300x48,ok300x56,Bool.or_self,Bool.not_false]
def rows298 : List Row := [r298,r299,r300]
theorem all298 : ∀ d ∈ rows298.map Row.D, Goal d := listed (by simp [rows298,pass298,pass299,pass300])
end PowerfulEuclid.Cube
