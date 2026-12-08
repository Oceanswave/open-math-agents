import ArithmeticPeakCells
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set MinkowskiSeparation.Jump

theorem orient_grid {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (seed:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x)
    (contact:IsLocalMax (fun t=>f t-t) x ∨ IsLocalMin (fun t=>f t-t) x) :
    ∃ y∈Ioo (0:ℝ) 1,∃ flip:Bool,BadlyApproximable y ∧ gridFixed y ∧ gridPeak y ∧
      ∀ i:ℕ,bit y i=(if flip then !(bit x i) else bit x i) := by
  have h:x∈Ioo (0:ℝ) (1/2):=⟨by linarith [seed.1],by linarith [seed.2]⟩
  have unit:x∈Ioo (0:ℝ) 1:=⟨h.1,by linarith [h.2]⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf h fx n j
  have bad:=tangent_badly_approximable hf h fx contact
  rcases contact with peak|low
  · exact ⟨x,unit,false,bad,(grid_fixed_iff hf ⟨unit.1.le,unit.2⟩ nd).mpr fx,
      (grid_peak_iff hf unit fx).mpr peak,fun _=>rfl⟩
  · have dom:1-x∈Ioo (0:ℝ) 1:=⟨by linarith [unit.2],by linarith [unit.1]⟩
    have fz:f (1-x)=1-x:=by rw [hf.2.2.2.1 x ⟨unit.1.le,unit.2.le⟩,fx]
    have peak:=reflected_maximum hf ⟨by linarith [seed.1],by linarith [seed.2]⟩ fx low
    exact ⟨1-x,dom,true,badly_reflect bad,(grid_fixed_iff hf ⟨dom.1.le,dom.2⟩ (nondyadic_reflect unit.1.le nd)).mpr fz,
      (grid_peak_iff hf dom fz).mpr peak,reflected_bit ⟨unit.1.le,unit.2.le⟩ nd⟩

theorem swaps_of_grid {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ} (unit:y∈Ioo (0:ℝ) 1)
    (bad:BadlyApproximable y) (match_:gridFixed y) (peak:gridPeak y) : finiteSwapConditions y := by
  have nd:Nondyadic y:=by
    rintro n j eq
    obtain ⟨c,cp,all_⟩:=bad
    have impossible:=all_ (j:ℤ) (2^n) (Nat.two_pow_pos _)
    push_cast at impossible
    rw [eq,sub_self,abs_zero,mul_zero] at impossible
    linarith
  have h:y∈Ico (0:ℝ) 1:=⟨unit.1.le,unit.2⟩
  have fy:=(grid_fixed_iff hf h nd).mp match_
  exact all_finite_swaps hf h fy nd (peak_conditions hf h fy nd ((grid_peak_iff hf unit fy).mp peak))

abbrev Four:=ℕ×ℕ×ℕ×ℕ
def identityFour:Four:=(1,0,0,1)
def nextFour (z:Four) (dir:Bool):Four:=
  if dir then (z.1+z.2.2.1,z.2.1+z.2.2.2,z.2.2.1,z.2.2.2)
  else (z.1,z.2.1,z.1+z.2.2.1,z.2.1+z.2.2.2)
def digitFrame (bit:ℕ→Bool) (n:ℕ):ℕ→Four:=
  Nat.rec identityFour (fun k z=>nextFour z (bit (n+k)))
def entries (w:Word):Four:=(w.a,w.b,w.c,w.d)

theorem frame_correct (bits:ℕ→Bool) (n k:ℕ):digitFrame bits n k=entries (digitsMatrix bits n k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change nextFour (digitFrame bits n k) (bits (n+k))=_
    rw [ih,digitsMatrix]
    cases b:bits (n+k) <;> simp [nextFour,entries,Word.merge,lbit,rbit]

def polynomial (b d M u v:ℤ) : ℤ:=
  ((2*b+d)*u+(b+d)*v)*((b+d)*u+(b+2*d)*v)-4*M*(u^2+3*u*v+v^2)
def signedCone (b d M:ℤ) (w:Four) (s:ℤ) : Bool :=
  let P:=polynomial b d M
  let A:=s*P w.1 w.2.1
  let C:=s*P w.2.2.1 w.2.2.2
  let B:=s*P (w.1+w.2.2.1) (w.2.1+w.2.2.2)-A-C
  strictCone A B C

theorem polarization (s:Box) (w:Word) :
    signedCone s.b s.d s.m (entries w) 1=forbidden01 s w ∧
    signedCone s.b s.d s.m (entries w) (-1)=forbidden10 s w := by
  let q:=(baseForm s.b s.d s.m).restrict w.a w.b w.c w.d
  have a:polynomial s.b s.d s.m w.a w.b=q.A:=by dsimp [polynomial,q,baseForm,Quadratic.restrict];ring
  have c:polynomial s.b s.d s.m w.c w.d=q.C:=by dsimp [polynomial,q,baseForm,Quadratic.restrict];ring
  have b:polynomial s.b s.d s.m (w.a+w.c) (w.b+w.d)=q.A+q.B+q.C:=by dsimp [polynomial,q,baseForm,Quadratic.restrict];ring
  dsimp only [signedCone,entries,forbidden01,forbidden10,Quadratic.positive]
  change strictCone _ _ _=strictCone q.A q.B q.C ∧ strictCone _ _ _=strictCone (-q.A) (-q.B) (-q.C)
  rw [a,b,c];simp only [one_mul,neg_one_mul];constructor <;> congr 1 <;> ring

#print axioms orient_grid
#print axioms swaps_of_grid
#print axioms frame_correct
#print axioms polarization
end MinkowskiSeparation.MixedGrowth.Chords.Swap

