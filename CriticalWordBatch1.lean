import FastChordWeights
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_longGap : ∀ a:Fin 256,fastAbove 44 8237470179067 (8512348085760+a.val) 8512348086139:=by decide +kernel
theorem forbid_longGap {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 36≠33251359710:=
  exclude_short (h:=8) (fun a=>fast_sound (cert_longGap a)) free_
#print axioms forbid_longGap

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps32 : ∀ a:Fin 8,fastAbove 47 69233764974063 (69233764974064+a.val) 69233781751279:=by decide +kernel
theorem forbid_gaps32 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 44≠8654220621758:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps32 a)) free_
#print axioms forbid_gaps32

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps23 : ∀ a:Fin 16,fastAbove 48 138467563502559 (138467563502560+a.val) 206566382827454:=by decide +kernel
theorem forbid_gaps23 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 44≠8654222718910:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps23 a)) free_
#print axioms forbid_gaps23

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps42 : ∀ a:Fin 8,fastAbove 52 2215480462392815 (2215480462392816+a.val) 2215480479170031:=by decide +kernel
theorem forbid_gaps42 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935057799102:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps42 a)) free_
#print axioms forbid_gaps42

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps33 : ∀ a:Fin 16,fastAbove 53 4430960958340063 (4430960958340064+a.val) 4430962032081887:=by decide +kernel
theorem forbid_gaps33 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935059896254:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps33 a)) free_
#print axioms forbid_gaps33

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps24 : ∀ a:Fin 32,fastAbove 54 8861924064163775 (8861924064163776+a.val) 13220248500957054:=by decide +kernel
theorem forbid_gaps24 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 49≠276935127005118:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_gaps24 a)) free_
#print axioms forbid_gaps24

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps52 : ∀ a:Fin 8,fastAbove 57 70895374779792879 (70895374779792880+a.val) 70895374796570095:=by decide +kernel
theorem forbid_gaps52 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921847474110:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps52 a)) free_
#print axioms forbid_gaps52

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps43 : ∀ a:Fin 16,fastAbove 58 141790749593140191 (141790749593140192+a.val) 141790750666882015:=by decide +kernel
theorem forbid_gaps43 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921849571262:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps43 a)) free_
#print axioms forbid_gaps43

end MinkowskiSeparation.MixedGrowth.Chords
