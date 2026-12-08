import TwoPeriodRatioRules
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks

def descentPair (n i k:ℕ):ℕ×ℕ:=ds (n+k) (descent n i k)

theorem capped_of_narrow (side:Bool) {n i k:ℕ} (h:narrowRatio (781/150) (n+k) (descent n i k)):
    capped side (descentPair n i k):=by
  obtain ⟨l,r⟩:=h
  have lo:150*((mesh (n+k) (descent n i k)).b:ℝ)<781*(mesh (n+k) (descent n i k)).d:=by linarith only [l]
  have hi:150*((mesh (n+k) (descent n i k)).d:ℝ)<781*(mesh (n+k) (descent n i k)).b:=by linarith only [r]
  cases side
  · exact_mod_cast hi
  · exact_mod_cast lo

theorem ten_digit_pair (n i k:ℕ):
    let d:=descent n i
    let t:=d (k+10)%1024
    d (k+10)=1024*d k+t ∧ descentPair n i (k+10)=(mat 10 t).act (descentPair n i k):=by
  let d:=descent n i
  let t:=d (k+10)%1024
  have parent:d (k+10)/1024=d k:=descent_parent n i k 10
  have eq:d (k+10)=1024*d k+t:=by dsimp [t];omega
  refine ⟨eq,?_⟩
  rw [descentPair,Nat.add_assoc n k 10 |>.symm]
  change ds (n+k+10) (d (k+10))=_
  rw [eq]
  exact at_block 10 (n+k) (d k) t (Nat.mod_lt _ (by decide))

theorem back_hot {n i:ℕ} (k:ℕ) (side:Bool) (cap:capped side (descentPair n i (k+10)))
    (heavy:hot side (descentPair n i (k+10))):
    hot (!side) (descentPair n i k) ∧ descent n i (k+10)=1024*descent n i k+turnTen side:=by
  let t:=descent n i (k+10)%1024
  obtain ⟨idx,mat_⟩:=ten_digit_pair n i k
  change descent n i (k+10)=1024*descent n i k+t at idx
  rw [mat_] at cap heavy
  have fit:t<1024:=Nat.mod_lt _ (by decide)
  obtain ⟨flat,notplain⟩:=hot_forces_flat fit (descentPair n i k) heavy
  obtain ⟨turn,prior⟩:=(ten_step_rule fit _ flat cap).resolve_left notplain
  exact ⟨prior,by rwa [turn] at idx⟩

theorem back_plain {n i:ℕ} (k:ℕ) (side:Bool) (cap:capped side (descentPair n i (k+10)))
    (cool:¬hot (!side) (descentPair n i k))
    (pure:descent n i (k+10)=fivePack side (descent n i (k+5))):
    descent n i (k+5)=fivePack (!side) (descent n i k):=by
  let d:=descent n i
  let t:=d (k+10)%1024
  have fit:t<1024:=Nat.mod_lt _ (by decide)
  obtain ⟨idx,mat_⟩:=ten_digit_pair n i k
  change d (k+10)=1024*d k+t at idx
  have flat:t%32=flatFive side:=by
    dsimp only [t,d];rw [pure]
    cases side <;> simp [fivePack,flatFive] <;> omega
  rw [mat_] at cap
  have result: t=plainTen side:=(ten_step_rule fit _ flat cap).resolve_right (fun h=>cool h.2)
  have parent:d (k+10)/32=d (k+5):=descent_parent n i (k+5) 5
  rw [result] at idx
  change d (k+5)=fivePack (!side) (d k)
  cases side <;> simp [plainTen,fivePack] at idx ⊢ <;> omega

#print axioms back_hot
#print axioms back_plain
end MinkowskiSeparation.MixedGrowth.Chords

