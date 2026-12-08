import FareySupportingChord
namespace MinkowskiSeparation.MixedGrowth.Chords
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded0 : ∀ j:Fin 8,above 6 31 (32+j.val) 47:=by decide +kernel
#print axioms excluded0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded1 : ∀ j:Fin 16,above 7 0 (32+j.val) 59:=by decide +kernel
#print axioms excluded1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded2 : ∀ j:Fin 256,above 12 0 (1536+j.val) 1915:=by decide +kernel
#print axioms excluded2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem excluded3 : ∀ j:Fin 16,above 11 1007 (1008+j.val) 1503:=by decide +kernel
#print axioms excluded3
end MinkowskiSeparation.MixedGrowth.Chords

