import FareyForbiddenProfiles
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation

def shortCounts (α : ℝ) (Q : ℕ→ℤ) (L : ℕ) : Prop :=
  ∀ t h:ℕ,0 < h → h < L → ⌊(h:ℝ)*α⌋ ≤ subcounts Q t h ∧ subcounts Q t h ≤ ⌈(h:ℝ)*α⌉

theorem subcounts_join (Q:ℕ→ℤ) (t r s:ℕ) :
    subcounts Q t r+subcounts Q (t+r) s=subcounts Q t (r+s) := by
  unfold subcounts;rw [Nat.add_assoc];ring

theorem shortCounts.proper {α:ℝ} {Q:ℕ→ℤ} {L:ℕ} (short : shortCounts α Q L) (t:ℕ) :
    properBalanced α (subcounts Q t) L := by
  intro i j ij _ len
  rw [shifted_disc _ _ _ _ _ ij.le,abs_lt]
  obtain ⟨a,b⟩:=short (t+i) (j-i) (by omega) len
  have A: (⌊((j-i:ℕ):ℝ)*α⌋:ℝ)≤ subcounts Q (t+i) (j-i):=by exact_mod_cast a
  have B: (subcounts Q (t+i) (j-i):ℝ)≤(⌈((j-i:ℕ):ℝ)*α⌉:ℤ):=by exact_mod_cast b
  unfold disc
  constructor <;> linarith only [A,B,Int.lt_floor_add_one (((j-i:ℕ):ℝ)*α),Int.ceil_lt_add_one (((j-i:ℕ):ℝ)*α)]

theorem context_sums (Q:ℕ→ℤ) {t L m r:ℕ} (rm:r≤ m) (ml:m≤ L)
    (sym:subcounts Q t (m-r)+subcounts Q t (L-(m-r))=subcounts Q t L) :
    subcounts Q t (m-r)+subcounts Q (t+L) r=subcounts Q (t+(L-(m-r))) m ∧
      (r≤ t → subcounts Q (t-r) r+subcounts Q t (m-r)=subcounts Q (t-r) m) := by
  have len:m-r≤ L:=by omega
  have z:=subcounts_join Q t (L-(m-r)) (m-r)
  rw [show L-(m-r)+(m-r)=L by omega] at z
  have y:=subcounts_join Q (t+(L-(m-r))) (m-r) r
  rw [show t+(L-(m-r))+(m-r)=t+L by omega,show m-r+r=m by omega] at y
  refine ⟨by omega,?_⟩
  intro rt
  have v:=subcounts_join Q (t-r) r (m-r)
  rwa [show t-r+r=t by omega,show r+(m-r)=m by omega] at v

namespace FareyBracket
variable {α:ℝ} (x:FareyBracket α)

theorem forced_exterior (irr:Irrational α) {Q:ℕ→ℤ} {t:ℕ}
    (short:shortCounts α Q (x.m+x.n)) (bad:¬mechanicalPrefix α (subcounts Q t) (x.m+x.n)) :
    let L:=x.m+x.n
    if (L:ℝ)*α < (x.a+x.b:ℤ) then
      ∀ r:ℕ,0 < r → r < x.m →
        subcounts Q (t+L) r=⌊(r:ℝ)*α⌋ ∧ (r≤ t → subcounts Q (t-r) r=⌊(r:ℝ)*α⌋)
    else
      ∀ r:ℕ,0 < r → r < x.n →
        subcounts Q (t+L) r=⌈(r:ℝ)*α⌉ ∧ (r≤ t → subcounts Q (t-r) r=⌈(r:ℝ)*α⌉) := by
  let L:=x.m+x.n
  let P:=subcounts Q t
  have z:P 0=0:=by simp [P,subcounts]
  have ml:x.m < L:=by dsimp[L];have:=x.np;omega
  have nl:x.n < L:=by dsimp[L];have:=x.mp;omega
  have proper:=short.proper t
  have all_:=(x.unique_forbidden_profile irr).2.2 P z proper bad
  dsimp only at all_ ⊢
  split <;> rename_i sign
  · rw [if_pos sign] at all_
    intro r rp rm
    let d:=x.m-r
    have dp:0 < d:=by dsimp[d];omega
    have dl:d < L:=by dsimp[d];omega
    have v:=all_ d dl.le
    change P d=upperProfile α L d at v
    rw [upperProfile,if_neg dp.ne',if_neg dl.ne,x.upper_parent_split irr rp rm] at v
    have sym:=reflected_prefix_sum z proper bad d dl.le
    obtain ⟨sums,mirror⟩:=context_sums Q rm.le ml.le sym
    have bound:= (short (t+(L-d)) x.m x.mp ml).2
    rw [x.ends.1] at bound
    have lo:=(short (t+L) r rp (rm.trans ml)).1
    change subcounts Q t d=_ at v
    change subcounts Q t d+subcounts Q (t+L) r=subcounts Q (t+(L-d)) x.m at sums
    refine ⟨by change subcounts Q (t+L) r=_;omega,?_⟩
    intro rt
    have upper:=(short (t-r) x.m x.mp ml).2
    rw [x.ends.1] at upper
    have low:=(short (t-r) r rp (rm.trans ml)).1
    have sum:=mirror rt
    change subcounts Q (t-r) r+subcounts Q t d=subcounts Q (t-r) x.m at sum
    omega
  · rw [if_neg sign] at all_
    intro r rp rn
    let d:=x.n-r
    have dp:0 < d:=by dsimp[d];omega
    have dl:d < L:=by dsimp[d];omega
    have v:=all_ d dl.le
    change P d=lowerProfile α L d at v
    rw [lowerProfile,if_neg dp.ne',if_neg dl.ne,x.lower_parent_split irr rp rn] at v
    have sym:=reflected_prefix_sum z proper bad d dl.le
    obtain ⟨sums,mirror⟩:=context_sums Q rn.le nl.le sym
    have bound:= (short (t+(L-d)) x.n x.np nl).1
    rw [x.ends.2] at bound
    have hi:=(short (t+L) r rp (rn.trans nl)).2
    change subcounts Q t d=_ at v
    change subcounts Q t d+subcounts Q (t+L) r=subcounts Q (t+(L-d)) x.n at sums
    refine ⟨by change subcounts Q (t+L) r=_;omega,?_⟩
    intro rt
    have lower:=(short (t-r) x.n x.np nl).1
    rw [x.ends.2] at lower
    have high:=(short (t-r) r rp (rn.trans nl)).2
    have sum:=mirror rt
    change subcounts Q (t-r) r+subcounts Q t d=subcounts Q (t-r) x.n at sum
    omega

end FareyBracket
#print axioms shortCounts.proper
#print axioms context_sums
#print axioms FareyBracket.forced_exterior
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

