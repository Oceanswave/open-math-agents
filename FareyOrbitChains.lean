import PeriodicLevelTest
import IntervalOrbitCrossing
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

theorem dyadic_inside {a b:ℝ} (A:0≤a) (B:b≤1) (lt:a<b):
    ∃n j:ℕ,j≤2^n ∧ a<(j:ℝ)/2^n ∧ (j:ℝ)/2^n<b:=by
  obtain ⟨u,au,ub⟩:=exists_between lt
  obtain ⟨v,uv,vb⟩:=exists_between ub
  obtain ⟨n,j,_,_,lo,hi,_⟩:=Orbit.coarsest (A.trans_lt au) (vb.trans_le B) uv
  have M:0<(2:ℝ)^n:=by positivity
  have left:u<(j:ℝ)/2^n:=(lt_div_iff₀ M).mpr (by simpa only [mul_comm] using lo)
  have right:(j:ℝ)/2^n<v:=(div_lt_iff₀ M).mpr (by simpa only [mul_comm] using hi)
  have bound:j≤2^n:=by exact_mod_cast (div_le_one M).mp ((right.trans vb).le.trans B)
  exact ⟨n,j,bound,au.trans left,right.trans vb⟩

/-- Each step compares the preceding ordinate with the next Farey vertex.
The direction is true for a certificate bounding the orbit from above. -/
def before (up:Bool) (x y:ℝ):Prop:=if up then x<y else y<x
def chain (up:Bool):List (ℕ×ℕ)→ℝ→ℝ→Prop
  | [],x,y=>before up x y
  | (n,j)::rest,x,y=>j≤2^n ∧ before up x (point n j) ∧ chain up rest ((j:ℝ)/2^n) y

theorem one_link {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (X:x∈Icc (0:ℝ) 1) (Y:y∈Icc (0:ℝ) 1) (up:Bool):
    before up (f x) y ↔ ∃n j:ℕ,j≤2^n ∧ before up x (point n j) ∧ before up ((j:ℝ)/2^n) y:=by
  have FX:=unit_iterate hf X 1
  change f x∈Icc (0:ℝ) 1 at FX
  have ord:=mono_strict hf
  cases up <;> simp only [before,Bool.false_eq_true,if_false,if_true]
  · constructor
    · intro h
      obtain ⟨n,j,fit,l,r⟩:=dyadic_inside Y.1 FX.2 h
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact ⟨n,j,fit,(ord.lt_iff_lt m X).mp (v.trans_lt r),l⟩
    · rintro ⟨n,j,fit,h,e⟩
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact e.trans (v ▸ ord m X h)
  · constructor
    · intro h
      obtain ⟨n,j,fit,l,r⟩:=dyadic_inside FX.1 Y.2 h
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact ⟨n,j,fit,(ord.lt_iff_lt X m).mp (l.trans_eq v.symm),r⟩
    · rintro ⟨n,j,fit,h,e⟩
      obtain ⟨m,v⟩:=mesh_value hf fit
      exact (v ▸ ord X m h).trans e

theorem chain_append (up:Bool) (cs:List (ℕ×ℕ)) (n j:ℕ) (x y:ℝ):
    chain up (cs++[(n,j)]) x y ↔ chain up cs x (point n j) ∧ j≤2^n ∧ before up ((j:ℝ)/2^n) y:=by
  induction cs generalizing x with
  | nil=>simp only [List.nil_append,chain];tauto
  | cons a cs ih=>
    rcases a with ⟨m,i⟩
    simp only [List.cons_append,chain,ih]
    tauto

theorem orbit_chain_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ} (X:x∈Icc (0:ℝ) 1)
    (Y:y∈Icc (0:ℝ) 1) (up:Bool) (k:ℕ):
    before up ((f^[k]) x) y ↔ ∃cs:List (ℕ×ℕ),cs.length=k ∧ chain up cs x y:=by
  induction k generalizing y with
  | zero=>
    constructor
    · exact fun h=>⟨[],rfl,h⟩
    · rintro ⟨cs,sz,g⟩;rw [List.length_eq_zero_iff.mp sz] at g;exact g
  | succ k ih=>
    rw [Function.iterate_succ_apply',one_link hf (unit_iterate hf X k) Y up]
    constructor
    · rintro ⟨n,j,fit,left,right⟩
      obtain ⟨cs,sz,ok⟩:=(ih (mesh_value hf fit).1).mp left
      exact ⟨cs++[(n,j)],by simp [sz],(chain_append ..).mpr ⟨ok,fit,right⟩⟩
    · rintro ⟨cs,sz,ok⟩
      rcases List.eq_nil_or_concat cs with nil|⟨rs,⟨n,j⟩,eq⟩
      · simp [nil] at sz
      · subst cs
        obtain ⟨prev,fit,right⟩:=(chain_append up rs n j x y).mp (by simpa only [List.concat_eq_append] using ok)
        have len:rs.length=k:=by simpa using sz
        exact ⟨n,j,fit,(ih (mesh_value hf fit).1).mpr ⟨rs,len,prev⟩,right⟩
#print axioms one_link
#print axioms orbit_chain_iff
end MinkowskiSeparation.LevelTest
