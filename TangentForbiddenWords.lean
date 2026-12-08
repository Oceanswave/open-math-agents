import TangentContactBlocks
import TangentChordCertificates
import SevenPointRunPairs
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def contactWords (s:ℕ→Bool):Prop:=∃ T:ℕ,∀ m≥T,
    block s m 3≠4 ∧ block s m 3≠2 ∧ block s m 4≠6 ∧ block s m 7≠63

theorem exclude_short {s:ℕ→Bool} {m k h q l r:ℕ}
    (cert:∀ a:Fin (2^h),above (k+h) l (2^h*q+a.val) r)
    (free_:∀ N l r:ℕ,¬above N l (block s m N) r):block s m k≠q:=by
  intro eq
  have chosen:=cert ⟨block s (m+k) h,block_lt ..⟩
  apply free_ (k+h) l r
  simpa only [block_append,eq] using chosen

theorem max_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    contactWords (bit x):=by
  obtain ⟨T,all_⟩:=supporting_blocks hf unit fx nd peak
  refine ⟨T,fun m late=>?_⟩
  have free_:=all_ m late
  exact ⟨exclude_short (h:=3) excluded0 free_,exclude_short (h:=4) excluded1 free_,
    exclude_short (h:=8) excluded2 free_,exclude_short (h:=4) excluded3 free_⟩

theorem min_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    contactWords (fun n=> !bit x n):=by
  obtain ⟨l,r⟩:=mem_cell.mp (lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l r
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have id:(fun n=> !bit x n)=bit (1-x):=funext (fun n=>(reflected_bit dom nd n).symm)
  rw [id]
  exact max_forbidden hf ⟨by linarith [dom.2],by linarith [half.1]⟩ (by rw [hf.2.2.2.1 x dom,fx])
    (nondyadic_reflect dom.1 nd) (reflected_maximum hf wide fx valley)

theorem seven_forbidden {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) (few:¬hasNine f) (half:y∈Ioo (0:ℝ) (1/2)) (fy:f y=y) (ne:y≠x):
    (y < x ∧ contactWords (bit y)) ∨ (x < y ∧ contactWords (fun n=> !bit y n)):=by
  rcases tangent_of_fewer_than_nine hf fx hx few half fy ne with ⟨lt,peak⟩|⟨gt,valley⟩
  · exact Or.inl ⟨lt,max_forbidden hf ⟨half.1.le,by linarith [half.2]⟩ fy (fun n j=>Orbit.no_left_dyadic hf half fy n j) peak⟩
  · exact Or.inr ⟨gt,min_forbidden hf half fy valley⟩

#print axioms max_forbidden
#print axioms min_forbidden
#print axioms seven_forbidden
end MinkowskiSeparation.MixedGrowth.Chords

