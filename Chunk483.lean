import Chunk198
namespace MinkowskiMidpoints.Batch.Compact
def m198 := decode 0x834fd 0x6541a 0x9b92e
def v234 := advance 36 m198 v198
set_option maxRecDepth 18000 in
private theorem ok198 : safe 36 (digit 36 v198) v198=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat198 : (quick 18 36 (digit 36 v198)).a=m198.a ∧ (quick 18 36 (digit 36 v198)).b=m198.b ∧ (quick 18 36 (digit 36 v198)).c=m198.c ∧ (quick 18 36 (digit 36 v198)).d=m198.d := by decide +kernel
theorem p234 : rowsR 234=[v234] := next 198 36 v198 m198 p198 ok198 mat198
theorem all234 : ∀ q, 36 ≤ q → q ≤ 234 → (rowsR q).length=1 := extend 198 36 v198 all198 p198 ok198
def m234 := decode 0x1d362d 0x17c76e 0x2aeb72
def v276 := advance 42 m234 v234
set_option maxRecDepth 18000 in
private theorem ok234 : safe 42 (digit 42 v234) v234=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat234 : (quick 18 42 (digit 42 v234)).a=m234.a ∧ (quick 18 42 (digit 42 v234)).b=m234.b ∧ (quick 18 42 (digit 42 v234)).c=m234.c ∧ (quick 18 42 (digit 42 v234)).d=m234.d := by decide +kernel
theorem p276 : rowsR 276=[v276] := next 234 42 v234 m234 p234 ok234 mat234
theorem all276 : ∀ q, 36 ≤ q → q ≤ 276 → (rowsR q).length=1 := extend 234 42 v234 all234 p234 ok234
def m276 := decode 0x145a8ff 0xf01c5f 0x86ad40
def v319 := advance 43 m276 v276
set_option maxRecDepth 18000 in
private theorem ok276 : safe 43 (digit 43 v276) v276=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat276 : (quick 18 43 (digit 43 v276)).a=m276.a ∧ (quick 18 43 (digit 43 v276)).b=m276.b ∧ (quick 18 43 (digit 43 v276)).c=m276.c ∧ (quick 18 43 (digit 43 v276)).d=m276.d := by decide +kernel
theorem p319 : rowsR 319=[v319] := next 276 43 v276 m276 p276 ok276 mat276
theorem all319 : ∀ q, 36 ≤ q → q ≤ 319 → (rowsR q).length=1 := extend 276 43 v276 all276 p276 ok276
def m319 := decode 0x10de287 0x1743800 0x1633f96
def v367 := advance 48 m319 v319
set_option maxRecDepth 18000 in
private theorem ok319 : safe 48 (digit 48 v319) v319=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat319 : (quick 18 48 (digit 48 v319)).a=m319.a ∧ (quick 18 48 (digit 48 v319)).b=m319.b ∧ (quick 18 48 (digit 48 v319)).c=m319.c ∧ (quick 18 48 (digit 48 v319)).d=m319.d := by decide +kernel
theorem p367 : rowsR 367=[v367] := next 319 48 v319 m319 p319 ok319 mat319
theorem all367 : ∀ q, 36 ≤ q → q ≤ 367 → (rowsR q).length=1 := extend 319 48 v319 all319 p319 ok319
def m367 := decode 0xf976a632 0xc0987cf3 0x6d627c4d
def v420 := advance 53 m367 v367
set_option maxRecDepth 18000 in
private theorem ok367 : safe 53 (digit 53 v367) v367=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat367 : (quick 18 53 (digit 53 v367)).a=m367.a ∧ (quick 18 53 (digit 53 v367)).b=m367.b ∧ (quick 18 53 (digit 53 v367)).c=m367.c ∧ (quick 18 53 (digit 53 v367)).d=m367.d := by decide +kernel
theorem p420 : rowsR 420=[v420] := next 367 53 v367 m367 p367 ok367 mat367
theorem all420 : ∀ q, 36 ≤ q → q ≤ 420 → (rowsR q).length=1 := extend 367 53 v367 all367 p367 ok367
def m420 := decode 0x1e4741cd27 0x19ad290145 0x16264c7f80
def v483 := advance 63 m420 v420
set_option maxRecDepth 18000 in
private theorem ok420 : safe 63 (digit 63 v420) v420=true := by decide +kernel
set_option maxRecDepth 45000 in
set_option maxHeartbeats 18000000 in
private theorem mat420 : (quick 18 63 (digit 63 v420)).a=m420.a ∧ (quick 18 63 (digit 63 v420)).b=m420.b ∧ (quick 18 63 (digit 63 v420)).c=m420.c ∧ (quick 18 63 (digit 63 v420)).d=m420.d := by decide +kernel
theorem p483 : rowsR 483=[v483] := next 420 63 v420 m420 p420 ok420 mat420
theorem all483 : ∀ q, 36 ≤ q → q ≤ 483 → (rowsR q).length=1 := extend 420 63 v420 all420 p420 ok420
end MinkowskiMidpoints.Batch.Compact
