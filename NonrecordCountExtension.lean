import IsolatedMediantCounts
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set

theorem mechanical_total {α:ℝ} {P:ℕ→ℤ} {h:ℕ} (word:mechanicalPrefix α P h):
    ⌊(h:ℝ)*α⌋ ≤ P h ∧ P h ≤ ⌈(h:ℝ)*α⌉:=by
  obtain ⟨β,int,total⟩:=word
  rw [←total h le_rfl]
  constructor
  · exact Int.floor_mono (by linarith [int.1])
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith only [int.2,Int.le_ceil ((h:ℝ)*α)]

theorem extend_short_counts {α:ℝ} (v:FareyBracket α) (irr:Irrational α) {Q:ℕ→ℤ} {S:ℕ}
    (mS:v.m ≤ S) (nS:v.n ≤ S) (base:shortCounts α Q (S+1)):shortCounts α Q (v.m+v.n):=by
  have at_ (h:ℕ) (bound:h < v.m+v.n):∀t,0 < h → ⌊(h:ℝ)*α⌋ ≤ subcounts Q t h ∧ subcounts Q t h ≤ ⌈(h:ℝ)*α⌉:=by
    induction h using Nat.strong_induction_on with
    | h h ih=>
      intro t hp
      by_cases small:h ≤ S
      · exact base t h hp (by omega)
      have all_:shortCounts α Q h:=fun t d dp dh=>ih d dh (by omega) t dp
      exact mechanical_total (v.no_forbidden_between irr (by omega) (by omega) bound (by simp [subcounts]) (all_.proper t))
  exact fun t h hp bound=>at_ h bound t hp

theorem shifted_zero_counts (s:ℕ→Bool) (T p h:ℕ):
    subcounts (zeroPrefix (fun i=>s (T+i))) p h=subcounts (zeroPrefix s) (T+p) h:=by
  induction h with
  | zero=>simp [subcounts]
  | succ h ih=>
    have x:=zero_delta (fun i=>s (T+i)) p h
    have y:=zero_delta s (T+p) h
    rw [Nat.add_assoc] at y
    omega

def upperChild {α:ℝ} (v:FareyBracket α) (below:((v.m+v.n:ℕ):ℝ)*α < (v.a+v.b:ℤ)):FareyBracket α where
  a:=v.a+v.b
  b:=v.b
  m:=v.m+v.n
  n:=v.n
  mp:=by have:=v.mp;omega
  np:=v.np
  det:=by push_cast;linear_combination v.det
  up:=by push_cast at below ⊢;linarith
  up_lt:=by push_cast;nlinarith only [v.up_lt,v.down]
  down:=v.down
  down_lt:=v.down_lt

def lowerChild {α:ℝ} (v:FareyBracket α) (above:((v.a+v.b:ℤ):ℝ) < ((v.m+v.n:ℕ):ℝ)*α):FareyBracket α where
  a:=v.a
  b:=v.a+v.b
  m:=v.m
  n:=v.m+v.n
  mp:=v.mp
  np:=by have:=v.np;omega
  det:=by push_cast;linear_combination v.det
  up:=v.up
  up_lt:=v.up_lt
  down:=by push_cast at above ⊢;linarith
  down_lt:=by push_cast;nlinarith only [v.down_lt,v.up]

#print axioms extend_short_counts
#print axioms shifted_zero_counts
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

