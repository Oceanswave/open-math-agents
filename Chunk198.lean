import Chunk75
namespace MinkowskiMidpoints.Batch.Compact
def m75 := decode 0x46 0x53 0x2b
def v87 := advance 12 m75 v75
set_option maxRecDepth 18000 in
private theorem ok75 : safe 12 (digit 12 v75) v75=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat75 : (quick 18 12 (digit 12 v75)).a=m75.a ∧ (quick 18 12 (digit 12 v75)).b=m75.b ∧ (quick 18 12 (digit 12 v75)).c=m75.c ∧ (quick 18 12 (digit 12 v75)).d=m75.d := by decide +kernel
theorem p87 : rowsR 87=[v87] := next 75 12 v75 m75 p75 ok75 mat75
theorem all87 : ∀ q, 36 ≤ q → q ≤ 87 → (rowsR q).length=1 := extend 75 12 v75 all75 p75 ok75
def m87 := decode 0x16f 0x243 0xce
def v102 := advance 15 m87 v87
set_option maxRecDepth 18000 in
private theorem ok87 : safe 15 (digit 15 v87) v87=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat87 : (quick 18 15 (digit 15 v87)).a=m87.a ∧ (quick 18 15 (digit 15 v87)).b=m87.b ∧ (quick 18 15 (digit 15 v87)).c=m87.c ∧ (quick 18 15 (digit 15 v87)).d=m87.d := by decide +kernel
theorem p102 : rowsR 102=[v102] := next 87 15 v87 m87 p87 ok87 mat87
theorem all102 : ∀ q, 36 ≤ q → q ≤ 102 → (rowsR q).length=1 := extend 87 15 v87 all87 p87 ok87
def m102 := decode 0x1f3 0x2d8 0x547
def v121 := advance 19 m102 v102
set_option maxRecDepth 18000 in
private theorem ok102 : safe 19 (digit 19 v102) v102=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat102 : (quick 18 19 (digit 19 v102)).a=m102.a ∧ (quick 18 19 (digit 19 v102)).b=m102.b ∧ (quick 18 19 (digit 19 v102)).c=m102.c ∧ (quick 18 19 (digit 19 v102)).d=m102.d := by decide +kernel
theorem p121 : rowsR 121=[v121] := next 102 19 v102 m102 p102 ok102 mat102
theorem all121 : ∀ q, 36 ≤ q → q ≤ 121 → (rowsR q).length=1 := extend 102 19 v102 all102 p102 ok102
def m121 := decode 0xe5d 0xa8c 0x1228
def v143 := advance 22 m121 v121
set_option maxRecDepth 18000 in
private theorem ok121 : safe 22 (digit 22 v121) v121=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat121 : (quick 18 22 (digit 22 v121)).a=m121.a ∧ (quick 18 22 (digit 22 v121)).b=m121.b ∧ (quick 18 22 (digit 22 v121)).c=m121.c ∧ (quick 18 22 (digit 22 v121)).d=m121.d := by decide +kernel
theorem p143 : rowsR 143=[v143] := next 121 22 v121 m121 p121 ok121 mat121
theorem all143 : ∀ q, 36 ≤ q → q ≤ 143 → (rowsR q).length=1 := extend 121 22 v121 all121 p121 ok121
def m143 := decode 0x3041 0x5269 0x4b8b
def v169 := advance 26 m143 v143
set_option maxRecDepth 18000 in
private theorem ok143 : safe 26 (digit 26 v143) v143=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat143 : (quick 18 26 (digit 26 v143)).a=m143.a ∧ (quick 18 26 (digit 26 v143)).b=m143.b ∧ (quick 18 26 (digit 26 v143)).c=m143.c ∧ (quick 18 26 (digit 26 v143)).d=m143.d := by decide +kernel
theorem p169 : rowsR 169=[v169] := next 143 26 v143 m143 p143 ok143 mat143
theorem all169 : ∀ q, 36 ≤ q → q ≤ 169 → (rowsR q).length=1 := extend 143 26 v143 all143 p143 ok143
def m169 := decode 0x15ced 0x23bee 0x1babd
def v198 := advance 29 m169 v169
set_option maxRecDepth 18000 in
private theorem ok169 : safe 29 (digit 29 v169) v169=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat169 : (quick 18 29 (digit 29 v169)).a=m169.a ∧ (quick 18 29 (digit 29 v169)).b=m169.b ∧ (quick 18 29 (digit 29 v169)).c=m169.c ∧ (quick 18 29 (digit 29 v169)).d=m169.d := by decide +kernel
theorem p198 : rowsR 198=[v198] := next 169 29 v169 m169 p169 ok169 mat169
theorem all198 : ∀ q, 36 ≤ q → q ≤ 198 → (rowsR q).length=1 := extend 169 29 v169 all169 p169 ok169
end MinkowskiMidpoints.Batch.Compact
