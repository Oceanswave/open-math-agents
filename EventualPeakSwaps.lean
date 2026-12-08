import ActualPeakSwaps
import TangentReflection
import ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Swaps MinkowskiSeparation.Jump

noncomputable def cellAt (x:ℝ) (n:ℕ) : Box:=mesh n (address x n)
noncomputable def tailAt (x:ℝ) (n:ℕ) : ℝ:=param (cellAt x (n+2)) x

def swapConditions (x:ℝ) : Prop :=
  ∃ T:ℕ,∀ n≥T,let s:=cellAt x n;let z:=tailAt x n
    0< z ∧ (bit x n=false → bit x (n+1)=true → pairMass s z≤4*s.m*energy 1 z) ∧
    (bit x n=true → bit x (n+1)=false → 4*s.m*energy 1 z≤ pairMass s z)

theorem peak_conditions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x) :
    swapConditions x := by
  obtain ⟨T,support⟩:=eventual_secants hf unit fx nd peak
  refine ⟨T,?_⟩
  intro n late
  let s:=cellAt x n
  let z:=tailAt x n
  let w:=digitsMatrix (bit x) n 2
  obtain ⟨_,_,sec⟩:=support n late
  obtain ⟨zp,ray_,_⟩:=support (n+2) (by omega)
  change 0 < z at zp
  change SecantSupport (ordinate f) s (param s x) at sec
  have hit:w.act s=cellAt x (n+2):=matrix_fits unit.1 n 2
  have bp:0 < s.b:=positive n (address x n)
  have dp:0 < (s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  have far:0 < (w.act s).b:=by rw [hit];exact positive _ _
  have interior:0 < (s.c:ℝ)-s.d*x:=by
    have right: x < (s.c:ℝ)/s.d:=(fixed_interior hf unit fx nd n).2.2
    linarith only [(lt_div_iff₀ dp).mp right]
  have id:=param_transport (s:=s) (w:=w) (x:=x) zp.le far interior (by rw [hit];exact ray_)
  change 0 < z ∧ _ ∧ _
  refine ⟨zp,?_,?_⟩
  · intro a b
    have eq:w=lbit.merge rbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,lbit]
    rw [eq] at id
    have e:param s x=u01 z:=by
      apply (eq_div_iff (by dsimp[u01];positivity : 2+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).1 sec
  · intro a b
    have eq:w=rbit.merge lbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,rbit]
    rw [eq] at id
    have e:param s x=u10 z:=by
      apply (eq_div_iff (by positivity : 1+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).2 sec

theorem oriented_conditions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (seed:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) :
    ∃ y:ℝ,∃ flip:Bool,(y=x ∨ y=1-x) ∧ f y=y ∧ swapConditions y ∧
      ∀ i:ℕ,bit y i=(if flip then !(bit x i) else bit x i) := by
  have h:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have nd:Nondyadic x:=fun n i=>Orbit.no_left_dyadic hf h fx n i
  have unit:x∈Ico (0:ℝ) 1:=⟨h.1.le,by linarith [h.2]⟩
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  rcases contact with peak|low
  · exact ⟨x,false,Or.inl rfl,fx,peak_conditions hf unit fx nd peak,fun _=>rfl⟩
  · have fixed:f (1-x)=1-x:=by rw [hf.2.2.2.1 x ⟨unit.1,unit.2.le⟩,fx]
    refine ⟨1-x,true,Or.inr rfl,fixed,peak_conditions hf ⟨by linarith [unit.2],by linarith [h.1]⟩ fixed
      (nondyadic_reflect unit.1 nd) (reflected_maximum hf wide fx low),?_⟩
    exact reflected_bit ⟨unit.1,unit.2.le⟩ nd

#print axioms peak_conditions
#print axioms oriented_conditions
end MinkowskiSeparation.MixedGrowth.Chords.Swap

