import FastChordWeights
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair33 : ∀ a:Fin 32,fastAbove 14 0 (7616+a.val) 7663:=by decide +kernel
theorem forbid_pair33 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 9≠238:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_pair33 a)) free_
#print axioms forbid_pair33

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair43 : ∀ a:Fin 64,fastAbove 16 30687 (31616+a.val) 31711:=by decide +kernel
theorem forbid_pair43 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 10≠494:=
  exclude_short (h:=6) (fun a=>fast_sound (cert_pair43 a)) free_
#print axioms forbid_pair43

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair55 : ∀ a:Fin 16,fastAbove 17 64479 (64480+a.val) 96190:=by decide +kernel
theorem forbid_pair55 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 13≠4030:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_pair55 a)) free_
#print axioms forbid_pair55

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_pair53 : ∀ a:Fin 128,fastAbove 18 126910 (128768+a.val) 128958:=by decide +kernel
theorem forbid_pair53 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 11≠1006:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_pair53 a)) free_
#print axioms forbid_pair53

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_shortGap : ∀ a:Fin 32,fastAbove 23 4126655 (4126656+a.val) 6156158:=by decide +kernel
theorem forbid_shortGap {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 18≠128958:=
  exclude_short (h:=5) (fun a=>fast_sound (cert_shortGap a)) free_
#print axioms forbid_shortGap

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps22 : ∀ a:Fin 8,fastAbove 42 2163555679727 (2163555679728+a.val) 3227599731679:=by decide +kernel
theorem forbid_gaps22 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 39≠270444459966:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps22 a)) free_
#print axioms forbid_gaps22

end MinkowskiSeparation.MixedGrowth.Chords
