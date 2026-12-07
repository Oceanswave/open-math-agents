import CompactPure
namespace PrimeFourthUniversal.Compact.Row7
open PrimeFourthCover PrimeFourthWindows PrimeFourthWide FullCountInput
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def al : compatible 75 base 1 inputs (build 7 716306294)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def valid : validChain [(guard 7 716306294,0)] (build 7 716306294)=true := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def fits : 7<(terminal [(guard 7 716306294,0)] (build 7 716306294)).length ∧ 716306294≤base 7+(slot (terminal [(guard 7 716306294,0)] (build 7 716306294)) 7).1 := by decide +kernel
set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
def pop : {n : ℕ // ones (716306294-base 7) (answerWord (build 7 716306294) 7 (716306294-base 7))=n} := ⟨713272108,by decide +kernel⟩
end PrimeFourthUniversal.Compact.Row7
