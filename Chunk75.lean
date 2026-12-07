import MillionSteps
namespace MinkowskiMidpoints.Batch.Compact
def m36 := decode 0x4 0x3 0x1
def v40 := advance 4 m36 v36
set_option maxRecDepth 18000 in
private theorem ok36 : safe 4 (digit 4 v36) v36=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat36 : (quick 18 4 (digit 4 v36)).a=m36.a ∧ (quick 18 4 (digit 4 v36)).b=m36.b ∧ (quick 18 4 (digit 4 v36)).c=m36.c ∧ (quick 18 4 (digit 4 v36)).d=m36.d := by decide +kernel
theorem p40 : rowsR 40=[v40] := next 36 4 v36 m36 p36 ok36 mat36
theorem all40 : ∀ q, 36 ≤ q → q ≤ 40 → (rowsR q).length=1 := extend 36 4 v36 all36 p36 ok36
def m40 := decode 0x4 0x3 0x1
def v44 := advance 4 m40 v40
set_option maxRecDepth 18000 in
private theorem ok40 : safe 4 (digit 4 v40) v40=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat40 : (quick 18 4 (digit 4 v40)).a=m40.a ∧ (quick 18 4 (digit 4 v40)).b=m40.b ∧ (quick 18 4 (digit 4 v40)).c=m40.c ∧ (quick 18 4 (digit 4 v40)).d=m40.d := by decide +kernel
theorem p44 : rowsR 44=[v44] := next 40 4 v40 m40 p40 ok40 mat40
theorem all44 : ∀ q, 36 ≤ q → q ≤ 44 → (rowsR q).length=1 := extend 40 4 v40 all40 p40 ok40
def m44 := decode 0x3 0x2 0x7
def v49 := advance 5 m44 v44
set_option maxRecDepth 18000 in
private theorem ok44 : safe 5 (digit 5 v44) v44=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat44 : (quick 18 5 (digit 5 v44)).a=m44.a ∧ (quick 18 5 (digit 5 v44)).b=m44.b ∧ (quick 18 5 (digit 5 v44)).c=m44.c ∧ (quick 18 5 (digit 5 v44)).d=m44.d := by decide +kernel
theorem p49 : rowsR 49=[v49] := next 44 5 v44 m44 p44 ok44 mat44
theorem all49 : ∀ q, 36 ≤ q → q ≤ 49 → (rowsR q).length=1 := extend 44 5 v44 all44 p44 ok44
def m49 := decode 0x13 0xe 0x4
def v57 := advance 8 m49 v49
set_option maxRecDepth 18000 in
private theorem ok49 : safe 8 (digit 8 v49) v49=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat49 : (quick 18 8 (digit 8 v49)).a=m49.a ∧ (quick 18 8 (digit 8 v49)).b=m49.b ∧ (quick 18 8 (digit 8 v49)).c=m49.c ∧ (quick 18 8 (digit 8 v49)).d=m49.d := by decide +kernel
theorem p57 : rowsR 57=[v57] := next 49 8 v49 m49 p49 ok49 mat49
theorem all57 : ∀ q, 36 ≤ q → q ≤ 57 → (rowsR q).length=1 := extend 49 8 v49 all49 p49 ok49
def m57 := decode 0x10 0xd 0xb
def v65 := advance 8 m57 v57
set_option maxRecDepth 18000 in
private theorem ok57 : safe 8 (digit 8 v57) v57=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat57 : (quick 18 8 (digit 8 v57)).a=m57.a ∧ (quick 18 8 (digit 8 v57)).b=m57.b ∧ (quick 18 8 (digit 8 v57)).c=m57.c ∧ (quick 18 8 (digit 8 v57)).d=m57.d := by decide +kernel
theorem p65 : rowsR 65=[v65] := next 57 8 v57 m57 p57 ok57 mat57
theorem all65 : ∀ q, 36 ≤ q → q ≤ 65 → (rowsR q).length=1 := extend 57 8 v57 all57 p57 ok57
def m65 := decode 0x25 0x1a 0x40
def v75 := advance 10 m65 v65
set_option maxRecDepth 18000 in
private theorem ok65 : safe 10 (digit 10 v65) v65=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat65 : (quick 18 10 (digit 10 v65)).a=m65.a ∧ (quick 18 10 (digit 10 v65)).b=m65.b ∧ (quick 18 10 (digit 10 v65)).c=m65.c ∧ (quick 18 10 (digit 10 v65)).d=m65.d := by decide +kernel
theorem p75 : rowsR 75=[v75] := next 65 10 v65 m65 p65 ok65 mat65
theorem all75 : ∀ q, 36 ≤ q → q ≤ 75 → (rowsR q).length=1 := extend 65 10 v65 all65 p65 ok65
end MinkowskiMidpoints.Batch.Compact
