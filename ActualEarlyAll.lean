import Residue87Reduction
import ActualEarlyLow
import ActualEarlyNext
import ActualEarly11
import ActualEarly12
import ActualEarly13a
import ActualEarly13b
import ActualEarly13c
import ActualEarly14a
namespace PrimeFourthUniversal.Cross.EarlySemantic
private theorem join {a b u v : ℕ} (x : hits 0 a=u) (y : hits a b=v) : hits 0 (a+b)=u+v := (append 0 a b).trans (congrArg₂ Nat.add x (by simpa using y))
theorem early87 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H2 := by
  have totalNext : hits 0 1021192007=824291119 := join (a:=510596004) (b:=510596003) (u:=378045966) (v:=446245153) sliceLow sliceNext
  have total11 : hits 0 1114027644=907529518 := join (a:=1021192007) (b:=92835637) (u:=824291119) (v:=83238399) totalNext slice11
  have total12 : hits 0 1206863281=990910416 := join (a:=1114027644) (b:=92835637) (u:=907529518) (v:=83380898) total11 slice12
  have total13a : hits 0 1237808493=1018840925 := join (a:=1206863281) (b:=30945212) (u:=990910416) (v:=27930509) total12 slice13a
  have total13b : hits 0 1268753705=1046908279 := join (a:=1237808493) (b:=30945212) (u:=1018840925) (v:=28067354) total13a slice13b
  have total13c : hits 0 1299698918=1075503197 := join (a:=1268753705) (b:=30945213) (u:=1046908279) (v:=28594918) total13b slice13c
  have total14a : hits 0 1330644130=1104847512 := join (a:=1299698918) (b:=30945212) (u:=1075503197) (v:=29344315) total13c slice14a
  exact missing 1330644130 1104847512 total14a
end PrimeFourthUniversal.Cross.EarlySemantic
