import MechanicalFactorDiscrepancy
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open Set

theorem reflected_prefix_sum {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) (h : ℕ) (fit : h≤ L) :
    P h+P (L-h)=P L := by
  by_cases nonzero:h=0
  · simp [nonzero,start]
  by_cases ne:h=L
  · simp [ne,start]
  have hp:0< h:=by omega
  have hl:h< L:=by omega
  have kp:0< L-h:=by omega
  have kl:L-h< L:=by omega
  have z:disc α P 0=0:=by simp [disc,start]
  have side (i:ℕ) (ip:0< i) (il:i< L) : -1< disc α P i ∧ disc α P i<1 ∧
      -1< disc α P L-disc α P i ∧ disc α P L-disc α P i<1 := by
    have b:=proper 0 i ip il.le (by omega)
    rw [z,sub_zero] at b
    exact ⟨(abs_lt.mp b).1,(abs_lt.mp b).2,abs_lt.mp (proper i L il le_rfl (by omega))⟩
  obtain ⟨a,b,c,d⟩:=side h hp hl
  obtain ⟨A,B,C,D⟩:=side (L-h) kp kl
  have large:=failure_at_ends start proper bad
  let X:=P h+P (L-h)-P L
  have eq:(X:ℝ)=disc α P h+disc α P (L-h)-disc α P L:=by
    dsimp[X,disc];rw [Nat.cast_sub fit];push_cast;ring
  have dist:(-1:ℝ)< X ∧ (X:ℝ)<1:=by
    rcases le_total 0 (disc α P L) with s|s
    · rw [abs_of_nonneg s] at large
      constructor <;> linarith only [eq,b,B,d,D,large]
    · rw [abs_of_nonpos s] at large
      constructor <;> linarith only [eq,a,A,c,C,large]
  have left:(-1:ℤ)< X:=by exact_mod_cast dist.1
  have right:X<(1:ℤ):=by exact_mod_cast dist.2
  dsimp[X] at left right;omega

theorem minimal_forbidden_palindrome {α : ℝ} {P : ℕ→ℤ} {L : ℕ} (start : P 0=0)
    (proper : properBalanced α P L) (bad : ¬mechanicalPrefix α P L) {i : ℕ} (fit : i< L) :
    P (i+1)-P i=P (L-i)-P (L-i-1) := by
  have x:=reflected_prefix_sum start proper bad i fit.le
  have y:=reflected_prefix_sum start proper bad (i+1) fit
  rw [show L-(i+1)=L-i-1 by omega] at y
  omega

noncomputable def upperProfile (α : ℝ) (L h:ℕ) : ℤ :=
  if h=0 then 0 else if h=L then ⌈h*α⌉+1 else ⌈h*α⌉

noncomputable def lowerProfile (α : ℝ) (L h:ℕ) : ℤ :=
  if h=0 then 0 else if h=L then ⌊h*α⌋-1 else ⌊h*α⌋

theorem upper_record_forbidden {α : ℝ} {L : ℕ} (pos : 0< L)
    (best : ∀ h:ℕ,0< h → h< L → (⌈L*α⌉:ℤ)-(L:ℝ)*α < (⌈h*α⌉:ℤ)-(h:ℝ)*α) :
    properBalanced α (upperProfile α L) L ∧ ¬mechanicalPrefix α (upperProfile α L) L := by
  let P:=upperProfile α L
  have z:disc α P 0=0:=by simp [disc,P,upperProfile]
  have e:disc α P L=(⌈L*α⌉:ℤ)-(L:ℝ)*α+1:=by dsimp[disc,P,upperProfile];simp [pos.ne'];ring
  have at_ (i:ℕ) (ip:0< i) (il:i< L):disc α P i=(⌈i*α⌉:ℤ)-(i:ℝ)*α:=by simp [disc,P,upperProfile,ip.ne',il.ne]
  have bounds (i:ℕ) : 0≤(⌈i*α⌉:ℤ)-(i:ℝ)*α ∧ (⌈i*α⌉:ℤ)-(i:ℝ)*α<1:=by
    exact ⟨sub_nonneg.mpr (Int.le_ceil _),by linarith only [Int.ceil_lt_add_one ((i:ℝ)*α)]⟩
  have inside (i:ℕ) (il:i< L):0≤ disc α P i ∧ disc α P i<1:=by
    by_cases iz:i=0
    · rw [iz,z];norm_num
    · rw [at_ i (by omega) il];exact bounds i
  constructor
  · intro i j lt cap short
    change |disc α P j-disc α P i|<1
    have x:=inside i (by omega)
    rw [abs_lt]
    by_cases last:j=L
    · subst j
      have ip:0< i:=by omega
      have g:=best i ip lt
      rw [at_ i ip lt,e]
      constructor <;> linarith only [g,(bounds i).2,(bounds L).1]
    · have y:=inside j (by omega)
      constructor <;> linarith only [x.1,x.2,y.1,y.2]
  · intro legal
    have v:=(intercept_iff_spread (P:=P) (by simp [P,upperProfile])).mp legal 0 (by omega) L le_rfl
    rw [z,e] at v
    linarith only [v,(bounds L).1]

theorem lower_record_forbidden {α : ℝ} {L : ℕ} (pos : 0< L)
    (best : ∀ h:ℕ,0< h → h< L → (L:ℝ)*α-(⌊L*α⌋:ℤ) < (h:ℝ)*α-(⌊h*α⌋:ℤ)) :
    properBalanced α (lowerProfile α L) L ∧ ¬mechanicalPrefix α (lowerProfile α L) L := by
  let P:=lowerProfile α L
  have z:disc α P 0=0:=by simp [disc,P,lowerProfile]
  have last:P L=⌊(L:ℝ)*α⌋-1:=by simp [P,lowerProfile,pos.ne']
  have e:disc α P L= -((L:ℝ)*α-(⌊L*α⌋:ℤ))-1:=by
    unfold disc;rw [last,Int.cast_sub,Int.cast_one];ring
  have at_ (i:ℕ) (ip:0< i) (il:i< L):disc α P i= -((i:ℝ)*α-(⌊i*α⌋:ℤ)):=by simp only [disc,P,lowerProfile,if_neg ip.ne',if_neg il.ne];ring
  have bounds (i:ℕ) : 0≤(i:ℝ)*α-(⌊i*α⌋:ℤ) ∧ (i:ℝ)*α-(⌊i*α⌋:ℤ)<1:=by
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one ((i:ℝ)*α)]⟩
  have inside (i:ℕ) (il:i< L): -1< disc α P i ∧ disc α P i≤0:=by
    by_cases iz:i=0
    · rw [iz,z];norm_num
    · rw [at_ i (by omega) il];constructor <;> linarith only [(bounds i).1,(bounds i).2]
  constructor
  · intro i j lt cap short
    change |disc α P j-disc α P i|<1
    have x:=inside i (by omega)
    rw [abs_lt]
    by_cases last:j=L
    · subst j
      have ip:0< i:=by omega
      have g:=best i ip lt
      rw [at_ i ip lt,e]
      constructor <;> linarith only [g,(bounds i).2,(bounds L).1]
    · have y:=inside j (by omega)
      constructor <;> linarith only [x.1,x.2,y.1,y.2]
  · intro legal
    have v:=(intercept_iff_spread (P:=P) (by simp [P,lowerProfile])).mp legal L le_rfl 0 (by omega)
    rw [z,e] at v
    linarith only [v,(bounds L).1]

#print axioms minimal_forbidden_palindrome
#print axioms upper_record_forbidden
#print axioms lower_record_forbidden
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

