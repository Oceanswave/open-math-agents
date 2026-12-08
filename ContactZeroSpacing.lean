import TangentForbiddenWords
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def recurrentDigits (s:ℕ→Bool):Prop:=∀ n:ℕ,∀ v:Bool,∃ j≥n,s j=v

def zeroSpacing (s:ℕ→Bool) (low high:ℕ):Prop:=∃ T:ℕ,∀ m≥T,s m=false →
    ∃ d:ℕ,low≤d ∧ d≤high ∧ s (m+d)=false ∧ ∀ j:ℕ,0 < j → j < d → s (m+j)=true

theorem oriented_spacing {s:ℕ→Bool} (contact:contactWords s) (recur:recurrentDigits s):zeroSpacing s 4 6:=by
  obtain ⟨T,free_⟩:=contact
  obtain ⟨M,mt,bit_⟩:=recur T true
  have isolated (m:ℕ) (late:M≤ m):s m=false → s (m+1)=true:=by
    induction m,late using Nat.le_induction with
    | base=>simp [bit_]
    | succ j late ih=>
      intro zero
      have prev:s j=true:=by cases eq:s j <;> simp_all
      cases next:s (j+1+1)
      · exfalso;apply (free_ j (by omega)).1
        simp [block,prev,zero,next]
      · rfl
  refine ⟨M,?_⟩
  intro m late zero
  obtain ⟨_,no010,no0110,no6⟩:=free_ m (by omega)
  have one:s (m+1)=true:=isolated m late zero
  have two:s (m+2)=true:=by
    cases eq:s (m+2)
    · exfalso;apply no010;simp [block,zero,one,eq]
    · rfl
  have three:s (m+3)=true:=by
    cases eq:s (m+3)
    · exfalso;apply no0110;simp [block,zero,one,two,eq]
    · rfl
  cases four:s (m+4)
  · exact ⟨4,by decide,by decide,four,by intro j pos lim;interval_cases j <;> assumption⟩
  cases five:s (m+5)
  · exact ⟨5,by decide,by decide,five,by intro j pos lim;interval_cases j <;> assumption⟩
  cases six:s (m+6)
  · exact ⟨6,by decide,by decide,six,by intro j pos lim;interval_cases j <;> assumption⟩
  · exfalso;apply no6;simp [block,zero,one,two,three,four,five,six]

theorem seven_spacing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (few:¬hasNine f) (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):
    (y < x ∧ zeroSpacing (bit y) 4 6) ∨ (x < y ∧ zeroSpacing (fun n=> !bit y n) 4 6):=by
  obtain ⟨B,_,both⟩:=seven_point_runs hf fx hx few half fy ne
  have rec_ : recurrentDigits (bit y):=by
    intro n v;obtain ⟨j,jn,_,val⟩:=both n v;exact ⟨j,jn,val⟩
  rcases seven_forbidden hf fx hx few half fy ne with ⟨lt,c⟩|⟨lt,c⟩
  · exact Or.inl ⟨lt,oriented_spacing c rec_⟩
  · refine Or.inr ⟨lt,oriented_spacing c ?_⟩
    intro n v;obtain ⟨j,jn,val⟩:=rec_ n (!v);exact ⟨j,jn,by simp [val]⟩

#print axioms oriented_spacing
#print axioms seven_spacing
end MinkowskiSeparation.MixedGrowth.Chords

