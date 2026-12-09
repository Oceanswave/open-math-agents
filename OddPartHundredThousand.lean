import PrimitiveCases100000
import ArithmeticPhaseSieve
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coarse_100000:(List.range 391).all (fun block=>(List.range 256).all
    (fun i=>testParts phaseSurvivors 100000 3 (block*256+i)))=true:=by decide +kernel

theorem beyond_100000 {b h t r:ℕ} {s:Bool} (fl:floorBound (49/400))
    (D:HistoryPacket b h s) (F:qden b h=2^t*r) (odd:Odd r):100000<r:=by
  by_contra! small
  obtain ⟨k,e,S⟩:=primitive_scale D.packet F odd
  have chk:=List.all_eq_true.mp (List.all_eq_true.mp coarse_100000 (r/256) (List.mem_range.mpr (by omega))) (r%256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show r/256*256+r%256=r by omega] at chk
  have limit (w:Bool):e/indexMod w<3:=by have:=S.ratio_hi;cases w <;> simp [indexMod] <;> omega
  exact rejected_phase_survivors fl D S odd (sieve_inclusion D.packet S odd small limit chk)

theorem first_reversal_odd_100000 (fl:floorBound (49/400)) (rev:reversedRow):
    ∃b h:ℕ,∃s:Bool,HistoryPacket b h s ∧ ∀t r:ℕ,qden b h=2^t*r → Odd r → 100000<r:=by
  obtain ⟨b,h,s,D⟩:=history_packet_at_first_reversal fl rev
  exact ⟨b,h,s,D,fun _ _=>beyond_100000 fl D⟩

#print axioms coarse_100000
#print axioms beyond_100000
#print axioms first_reversal_odd_100000
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
