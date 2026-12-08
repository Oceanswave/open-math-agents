import FastChordWeights
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps34 : ∀ a:Fin 128,fastAbove 61 1134326005335056123 (1134326005335056128+a.val) 1134326280212963067:=by decide +kernel
theorem forbid_gaps34 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 54≠8861921916680126:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps34 a)) free_
#print axioms forbid_gaps34

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps62 : ∀ a:Fin 8,fastAbove 62 2268651992936594927 (2268651992936594928+a.val) 2268651992953372143:=by decide +kernel
theorem forbid_gaps62 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499117074366:=
  exclude_short (h:=3) (fun a=>fast_sound (cert_gaps62 a)) free_
#print axioms forbid_gaps62

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps53 : ∀ a:Fin 16,fastAbove 63 4537303985906744287 (4537303985906744288+a.val) 4537303986980486111:=by decide +kernel
theorem forbid_gaps53 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499119171518:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps53 a)) free_
#print axioms forbid_gaps53

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps44 : ∀ a:Fin 128,fastAbove 66 36298431895843888891 (36298431895843888896+a.val) 36298432170721795835:=by decide +kernel
theorem forbid_gaps44 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 59≠283581499186280382:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps44 a)) free_
#print axioms forbid_gaps44

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps63 : ∀ a:Fin 16,fastAbove 68 145193727547942075359 (145193727547942075360+a.val) 145193727549015817183:=by decide +kernel
theorem forbid_gaps63 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 64≠9074607971746379710:=
  exclude_short (h:=4) (fun a=>fast_sound (cert_gaps63 a)) free_
#print axioms forbid_gaps63

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps54 : ∀ a:Fin 128,fastAbove 71 1161549820392126537467 (1161549820392126537472+a.val) 1161549820667004444411:=by decide +kernel
theorem forbid_gaps54 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 64≠9074607971813488574:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps54 a)) free_
#print axioms forbid_gaps54

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps64 : ∀ a:Fin 128,fastAbove 76 37169594252273171291899 (37169594252273171291904+a.val) 37169594252548049198843:=by decide +kernel
theorem forbid_gaps64 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 69≠290387455095884150718:=
  exclude_short (h:=7) (fun a=>fast_sound (cert_gaps64 a)) free_
#print axioms forbid_gaps64

set_option maxRecDepth 160000 in
set_option maxHeartbeats 10000000 in
theorem cert_gaps66 : ∀ a:Fin 1,fastAbove 79 292634387535315725121503 (297356754018185370335166+a.val) 297356754018185370335199:=by decide +kernel
theorem forbid_gaps66 {s:ℕ→Bool} {m:ℕ} (free_:∀ N l r:ℕ,¬above N l (block s m N) r):
    block s m 79≠297356754018185370335166:=
  exclude_short (h:=0) (fun a=>fast_sound (cert_gaps66 a)) free_
#print axioms forbid_gaps66

end MinkowskiSeparation.MixedGrowth.Chords
