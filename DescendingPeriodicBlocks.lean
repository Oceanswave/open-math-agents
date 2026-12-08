import FiveBlockRigidity
import RecurrentFiveShears
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh

theorem back_five {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i k:ℕ) (side:Bool) (early:narrowRatio U (n+k) (descent n i k))
    (late:narrowRatio U (n+k+10) (descent n i (k+10)))
    (block:descent n i (k+10)=fivePack side (descent n i (k+5))) :
    descent n i (k+5)=fivePack (!side) (descent n i k) := by
  let d:=descent n i
  let t:=d (k+5)%32
  have parent:d (k+5)/32=d k:=descent_parent n i k 5
  have idx:32*d k+t=d (k+5):=by rw [←parent];exact Nat.div_add_mod _ _
  have last:narrowRatio U (n+k+5+5) (fivePack side (32*d k+t)):=by
    rw [idx,←block];exact late
  rw [show descent n i (k+5)=32*d k+t from idx.symm]
  exact force_prior_five cut big (n+k) (d k) t (Nat.mod_lt _ (by decide)) side early last

def pairedBlock (side:Bool):ℕ:=if side then 992 else 31

theorem pair_pack (side:Bool) (i:ℕ):fivePack (!side) (fivePack side i)=1024*i+pairedBlock side := by
  cases side <;> simp [fivePack,pairedBlock] <;> omega

theorem rigid_prefix {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U)
    (n i base s:ℕ) (side:Bool)
    (stay:∀ k:ℕ,base≤k → narrowRatio U (n+k) (descent n i k))
    (block:descent n i (base+10*s+5)=fivePack side (descent n i (base+10*s))) :
    descent n i (base+10*s)=repeatedIndex 1024 (pairedBlock side) (descent n i base) s := by
  induction s with
  | zero=>simp [repeatedIndex]
  | succ s ih=>
    let a:=base+10*s
    have split_:base+10*(s+1)=a+10:=by dsimp[a];omega
    rw [split_] at block ⊢
    have S (k:ℕ) (ge:base≤k):narrowRatio U (n+k+10) (descent n i (k+10)):=by
      simpa only [Nat.add_assoc] using stay (k+10) (by omega)
    have B:descent n i (a+5+10)=fivePack side (descent n i (a+5+5)):=by
      simpa only [show a+5+10=a+10+5 by omega,show a+5+5=a+10 by omega] using block
    have back:=back_five cut big n i (a+5) side (stay _ (by dsimp[a];omega)) (S _ (by dsimp[a];omega)) B
    rw [show a+5+5=a+10 by omega] at back
    have twice:=back_five cut big n i a (!side) (stay _ (by dsimp[a];omega)) (S _ (by dsimp[a];omega)) back
    rw [Bool.not_not] at twice
    have prev:=ih twice
    change descent n i a=_ at prev
    rw [back,twice,pair_pack,prev,repeatedIndex,Nat.mul_comm 1024]

theorem recurrent_wide_ratio {U:ℝ} (cut:5*U^2≤22*U+21) (big:5 < U) {n i:ℕ}
    (rev:reversedEdge n i) (T:ℕ):
    ∃ k:ℕ, T < n+k ∧ ¬narrowRatio U (n+k) (descent n i k) := by
  by_contra! stay
  obtain ⟨h,u,v,late,rfl,rfl,ending⟩:=recurrent_five_block rev (12*(n+T+20))
  obtain ⟨side,block⟩:∃ side:Bool,descent n i (h+5)=fivePack side (descent n i h):=by
    rcases ending with L|R
    · exact ⟨false,by simpa [fivePack,Nat.mul_comm] using L⟩
    · exact ⟨true,by simpa [fivePack,Nat.mul_comm] using R⟩
  let base:=T+1+(h-(T+1))%10
  let s:=(h-(T+1))/10
  have eq:base+10*s=h:=by dsimp [base,s];omega
  have bound:n+base+10 ≤ s+1:=by dsimp[base,s];omega
  have low:∀ k:ℕ,base≤k → narrowRatio U (n+k) (descent n i k):=by
    intro k hk;exact stay k (by dsimp[base] at hk;omega)
  have final:=rigid_prefix cut big n i base s side low (by rwa [eq])
  rw [eq] at final
  have actual:reversedEdge ((n+base)+10*s) (repeatedIndex (2^10) (pairedBlock side) (descent n i base) s):=by
    rw [Nat.add_assoc,eq]
    rw [show (2:ℕ)^10=1024 by decide,←final]
    exact descent_reversed rev h
  have mix:0<pairedBlock side ∧ pairedBlock side+1<(2:ℕ)^10:=by cases side <;> decide
  have cap:=mixed_period_cap mix actual
  omega

#print axioms back_five
#print axioms pair_pack
#print axioms rigid_prefix
#print axioms recurrent_wide_ratio
end MinkowskiSeparation.MixedGrowth.Chords

