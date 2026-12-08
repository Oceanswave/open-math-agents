import BinaryRunObstruction
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh MinkowskiLocalSlopes.Mesh.Blocks MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 MinkowskiCF Set Finset

theorem length_at_least {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Ioo (0:ℝ) 1)
    (irr:Irrational (halfImage f x)) (m:ℕ):m≤cfLength x m:=by
  induction m generalizing x with
  | zero=>exact Nat.zero_le _
  | succ m ih=>
    have a:1 ≤ coefficient x:=Nat.le_floor (by simpa using (one_lt_div hx.1).mpr hx.2 |>.le)
    obtain ⟨_,gx,iz,_,_,_⟩:=gauss_half_step hf hx irr
    have prev:=ih gx iz
    rw [cfLength];omega

private theorem virtual_first {x:ℝ} (seed:x∈Ioo (5/12:ℝ) (3/7)) {w:ℕ} (width:w=3 ∨ w=4):
    equalAt (x/2) 0 w=0:=by
  have xp:0<x:=by linarith [seed.1]
  have three:indexAt (x/2) 3=1:=by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> norm_num <;> linarith [seed.1,seed.2]
  have four:indexAt (x/2) 4=3:=by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> norm_num <;> linarith [seed.1,seed.2]
  rcases width with rfl|rfl <;> norm_num [equalAt,equalSuffix,three,four]

theorem strip_virtual {x:ℝ} (seed:x∈Ioo (5/12:ℝ) (3/7)) {w:ℕ} (width:w=3 ∨ w=4) (n:ℕ):
    windowSum w (x/2) (n+1)=windowSum w x n:=by
  unfold windowSum
  rw [sum_range_succ',virtual_first seed width,Nat.add_zero]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm j 1]
  exact equal_shift (a:=1) (y:=x/2) (t:=x) (by ring) j w

theorem run_sum_on_fixed {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (seed:x∈Ioo (5/12:ℝ) (3/7))
    (fx:f x=x) (m:ℕ) (mp : 0 < m):
    constantWindows x (cfLength x m-1)=runValue 3 x m+runValue 4 x m:=by
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have unit:x∈Ioo (0:ℝ) 1:=⟨half.1,by linarith [half.2]⟩
  have irr:Irrational (halfImage f x):=by
    rw [halfImage,fx]
    simpa using (MinkowskiLocalSlopes.Mesh.Orbit.left_irrational hf half fx).div_natCast (by decide : (2:ℕ)≠0)
  have fit:=length_at_least hf unit irr m
  have value (w:ℕ) (width:w=3 ∨ w=4):windowSum w x (cfLength x m-1)=runValue w x m:=by
    rw [←strip_virtual seed width,show cfLength x m-1+1=cfLength x m by omega]
    simpa only [halfImage,fx] using run_count_exact hf unit irr m width
  rw [equal_digit_count,sum_add_distrib]
  exact congrArg₂ (·+·) (value 3 (Or.inl rfl)) (value 4 (Or.inr rfl))

theorem five_of_coefficient_dips (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → ∀ N:ℕ,∃ m>N,50*(runValue 3 x m+runValue 4 x m)≤21*(cfLength x m-1)):
    type_of% @OMA.S_oeis_a048820.main:=by
  apply five_of_binary_dips
  intro f hf x seed fx N
  obtain ⟨m,late,bound⟩:=each f hf x seed fx N
  have half:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have irr:Irrational (halfImage f x):=by
    rw [halfImage,fx]
    simpa using (MinkowskiLocalSlopes.Mesh.Orbit.left_irrational hf half fx).div_natCast (by decide : (2:ℕ)≠0)
  have len:=length_at_least hf ⟨half.1,by linarith [half.2]⟩ irr m
  exact ⟨cfLength x m-1,by omega,by rwa [run_sum_on_fixed hf seed fx m (by omega)]⟩

#print axioms run_sum_on_fixed
#print axioms five_of_coefficient_dips
end MinkowskiSeparation.RunGrowth.Continuant

