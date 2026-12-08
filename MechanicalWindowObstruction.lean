import UniformContactFrequency
import SturmianContactCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open Set
noncomputable section

def legalWindow (s:ℕ→Bool) (α:ℝ) (T L:ℕ):Prop:=
  ∀j r:ℕ,0 < r → j+r ≤ L → ⌊(r:ℝ)*α⌋ ≤ subcounts (zeroPrefix s) (T+j) r ∧
    subcounts (zeroPrefix s) (T+j) r ≤ ⌈(r:ℝ)*α⌉

theorem mechanical_window {s:ℕ→Bool} {α:ℝ} {T L:ℕ} (good:legalWindow s α T L):
    ∃β∈Ico (0:ℝ) 1,∀i < L,s (T+i)=digit α β i:=by
  let P:=subcounts (zeroPrefix s) T
  have z:P 0=0:=by simp [P,subcounts]
  have step (i j:ℕ) (ij:i < j) (jl:j ≤ L):|disc α P j-disc α P i| < 1:=by
    have bounds:=good i (j-i) (by omega) (by omega)
    have a:(⌊((j-i:ℕ):ℝ)*α⌋:ℝ) ≤ subcounts (zeroPrefix s) (T+i) (j-i):=by exact_mod_cast bounds.1
    have b:(subcounts (zeroPrefix s) (T+i) (j-i):ℝ) ≤ (⌈((j-i:ℕ):ℝ)*α⌉:ℤ):=by exact_mod_cast bounds.2
    change |disc α (subcounts (zeroPrefix s) T) j-disc α (subcounts (zeroPrefix s) T) i| < 1
    rw [shifted_disc _ _ _ _ _ ij.le,abs_lt];unfold disc
    constructor <;> linarith only [a,b,Int.lt_floor_add_one (((j-i:ℕ):ℝ)*α),Int.ceil_lt_add_one (((j-i:ℕ):ℝ)*α)]
  obtain ⟨β,unit,ints⟩:mechanicalPrefix α P L:=by
    apply (intercept_iff_spread z).mpr
    intro i il j jl
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (abs_lt.mp (step i j lt jl)).2
    · simp [eq]
    · linarith only [(abs_lt.mp (step j i gt il)).1]
  refine ⟨β,unit,?_⟩
  intro i il
  have h:=zero_delta s T i
  change P (i+1)-P i=(if s (T+i) then 0 else 1) at h
  unfold digit orbit;rw [ints (i+1) (by omega),ints i il.le]
  cases b:s (T+i) <;> simp [b] at h ⊢ <;> omega

theorem badly_approximable_windows {x:ℝ} (xp:0≤x) (bad:BadlyApproximable x):
    ∃C:ℕ,∀T:ℕ,∀α:ℝ,Irrational α → 0 < α → α < 1 →
      ¬legalWindow (bit x) α T (400*(T+C+3)):=by
  obtain ⟨C,cap⟩:=bounded_repeat_excess xp bad
  refine ⟨C,?_⟩
  intro T α irr lo hi good
  obtain ⟨β,_,match_⟩:=mechanical_window good
  obtain ⟨a,b,t,ab,fit,large,eq⟩:=all_slopes_repeat irr lo hi β (T+C)
  have bnd:b+t≤400*(T+C+3):=fit
  have same:block (bit x) (T+a) t=block (bit x) (T+b) t:=by
    rw [transfer_block match_ a t (by omega),transfer_block match_ b t bnd,eq]
  have excess:=cap (T+a) (T+b) t (by omega) same
  omega

#print axioms mechanical_window
#print axioms badly_approximable_windows
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

