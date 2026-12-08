import TangentReflection
import SevenPointBadApproximation
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection

def restrictedPairs (bits:ℕ→Bool):Prop:=∃ N:ℕ,∀ n≥N,∀ r s:ℕ,
  bits n=false → bits (n+1)=true → (∀ j < r,bits (n+2+j)=true) →
  (∀ j < s,bits (n+2+r+j)=false) → bits (n+2+r+s)=true → r≤7 ∧ s≤5

theorem local_min_run_pairs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (half:x∈Ioo (0:ℝ) (1/2)) (fx:f x=x) (valley:IsLocalMin (fun t=>f t-t) x):
    restrictedPairs (fun n=> !bit x n):=by
  obtain ⟨l,r⟩:=mem_cell.mp (lower_seed hf half fx)
  norm_num [CenterGrowth.Located] at l r
  have dom:x∈Icc (0:ℝ) 1:=⟨half.1.le,by linarith [half.2]⟩
  have wide:x∈Icc (1/4:ℝ) (3/4):=⟨by linarith,by linarith⟩
  have wide':1-x∈Icc (1/4:ℝ) (3/4):=⟨by linarith [wide.2],by linarith [wide.1]⟩
  have nd:Nondyadic x:=fun n j=>Orbit.no_left_dyadic hf half fx n j
  have fix:f (1-x)=1-x:=by rw [hf.2.2.2.1 x dom,fx]
  obtain ⟨N,all_⟩:=interior_max_window hf wide' fix (nondyadic_reflect dom.1 nd) (reflected_maximum hf wide fx valley)
  have id:(fun n=> !bit x n)=bit (1-x):=funext (fun n=>(reflected_bit dom nd n).symm)
  rw [id]
  refine ⟨N,?_⟩
  intro n late r s a b c d e
  exact run_pair_limits (run_pair_test (by linarith [half.2]) (by linarith [half.1]) n r s a b c d e (all_ _ (by omega)) (all_ _ (by omega)))

theorem seven_point_orientation {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y:ℝ}
    (fx:f x=x) (hx:∀ n,x∈bracket n) (few:¬hasNine f) (half:y∈Ioo (0:ℝ) (1/2))
    (fy:f y=y) (ne:y≠x):(y < x ∧ restrictedPairs (bit y)) ∨ (x < y ∧ restrictedPairs (fun n=> !bit y n)):=by
  rcases tangent_of_fewer_than_nine hf fx hx few half fy ne with ⟨lt,m⟩|⟨gt,m⟩
  · exact Or.inl ⟨lt,local_max_run_pairs hf half fy m⟩
  · exact Or.inr ⟨gt,local_min_run_pairs hf half fy m⟩

#print axioms local_min_run_pairs
#print axioms seven_point_orientation
end MinkowskiSeparation.MixedGrowth

