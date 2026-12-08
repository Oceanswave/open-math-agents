import BackwardsRatioStates
namespace MinkowskiSeparation.MixedGrowth.Chords

def turnTwenty (side:Bool):ℕ:=1024*turnTen (!side)+turnTen side

theorem hot_prefix {n i:ℕ} (base s E:ℕ) (side:Bool)
    (stay:∀k≥base,k ≤ E → ∀b:Bool,capped b (descentPair n i k))
    (lim:base+20*s ≤ E) (h:hot side (descentPair n i (base+20*s))):
    descent n i (base+20*s)=repeatedIndex (2^20) (turnTwenty side) (descent n i base) s:=by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let a:=base+20*s
    have eq:base+20*(s+1)=a+10+10:=by dsimp [a];omega
    rw [eq] at lim h ⊢
    have C (k:ℕ) (ge:base≤k) (ends:k+10 ≤ E) (b:Bool):capped b (descentPair n i (k+10)):=stay _ (by omega) ends _
    have ge:base≤a:=Nat.le_add_right .. 
    obtain ⟨h1,p1⟩:=back_hot (a+10) side (C _ (by omega) (by omega) _) h
    obtain ⟨h0,p0⟩:=back_hot a (!side) (C _ ge (by omega) _) h1
    rw [Bool.not_not] at h0
    have before:=ih (by omega) h0
    change descent n i a=_ at before
    rw [p1,p0,before,repeatedIndex]
    unfold turnTwenty
    norm_num
    <;> ring

theorem eventually_no_hot {n i:ℕ} (rev:reversedEdge n i) (T E:ℕ)
    (stay:∀k≥T,k ≤ E → ∀b:Bool,capped b (descentPair n i k)):
    ∀k≥40*(n+T+48),k ≤ E → ∀b:Bool,¬hot b (descentPair n i k):=by
  intro k late lim side heavy
  let base:=T+(k-T)%20
  let s:=(k-T)/20
  have e:base+20*s=k:=by dsimp [base,s];omega
  have bound:n+base+20 ≤ s+1:=by dsimp [base,s];omega
  have low:∀j≥base,j ≤ E → ∀b:Bool,capped b (descentPair n i j):=fun j ge=>stay j (by dsimp [base] at ge;omega)
  have eq:=hot_prefix base s E side low (by omega) (e ▸ heavy)
  have w:reversedEdge ((n+base)+20*s) (repeatedIndex (2^20) (turnTwenty side) (descent n i base) s):=by
    rw [Nat.add_assoc,←eq,e]
    exact descent_reversed rev k
  have mix:0<turnTwenty side ∧ turnTwenty side+1<(2:ℕ)^20:=by cases side <;> decide
  have cap:=mixed_period_cap mix w;omega

theorem plain_prefix {n i:ℕ} (base s E:ℕ) (side:Bool)
    (stay:∀k≥base,k ≤ E → ∀b:Bool,capped b (descentPair n i k))
    (cool:∀k≥base,k ≤ E → ∀b:Bool,¬hot b (descentPair n i k))
    (lim:base+10*s+5 ≤ E) (block:descent n i (base+10*s+5)=fivePack side (descent n i (base+10*s))):
    descent n i (base+10*s)=repeatedIndex 1024 (pairedBlock side) (descent n i base) s:=by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let a:=base+10*s
    have e:base+10*(s+1)=a+10:=by dsimp [a];omega
    rw [e] at lim block ⊢
    have ge:base≤a:=Nat.le_add_right ..
    have last:descent n i (a+5+10)=fivePack side (descent n i (a+5+5)):=by
      simpa only [show a+5+10=a+10+5 by omega,show a+5+5=a+10 by omega] using block
    have one:=back_plain (a+5) side (stay _ (by omega) (by omega) _) (cool _ (by omega) (by omega) _) last
    rw [show a+5+5=a+10 by omega] at one
    have two:=back_plain a (!side) (stay _ (by omega) (by omega) _) (cool _ ge (by omega) _) one
    rw [Bool.not_not] at two
    have prior:=ih (by omega) two
    change descent n i a=_ at prior
    rw [one,two,pair_pack,prior,repeatedIndex,Nat.mul_comm 1024]

#print axioms eventually_no_hot
#print axioms plain_prefix
end MinkowskiSeparation.MixedGrowth.Chords

