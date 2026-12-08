import GlobalCuspIndices
import GlobalSternUnits
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Bisection.GlobalReturn CenterGrowth

def lowerReturn (n j : ℕ) : Prop := j=1 ∨ 2*(j+1)=2^n ∨ (n,j)=(5,13) ∨ (n,j)∈fiveReturns
instance (n j : ℕ) : Decidable (lowerReturn n j):=by unfold lowerReturn;infer_instance

theorem two_cusps (k : ℕ) : cuspL (state (8+k) 0) ∧ cuspR (state (8+k) (128*2^k-1)) := by
  induction k with
  | zero=>decide +kernel
  | succ k ih=>
    have p:0<(2:ℕ)^k:=Nat.two_pow_pos _
    have e:128*2^(k+1)-1=2*(128*2^k-1)+1:=by rw [pow_succ];omega
    have fit:128*2^k-1<2^(8+k):=by rw [pow_add];norm_num;omega
    have l:=((stable_cusps (regular_mesh (8+k) 0 (Nat.two_pow_pos _))).1 ih.1).1
    have r:=((stable_cusps (regular_mesh (8+k) _ fit)).2 ih.2).1
    rw [show 8+(k+1)=8+k+1 by omega,e]
    constructor
    · change cuspL (encode (mesh (8+k+1) (2*0)))
      rw [mesh_left,encode_left];exact l
    · change cuspR (encode (mesh (8+k+1) (2*(128*2^k-1)+1)))
      rw [mesh_right,encode_right];exact r

theorem positive_at_cusp {m i : ℕ} (late : 8 ≤ m) (edge : i=0 ∨ 2*(i+1)=2^m) :
    0<leftWeight m i ∧ 0<rightWeight m i := by
  let k:=m-8
  have e:m=8+k:=by dsimp[k];omega
  have scale:2^m=256*2^k:=by nth_rw 1 [e];rw [pow_add];norm_num
  have fit:i<2^m:=by have:=Nat.two_pow_pos m;omega
  have c : cuspL (state m i) ∨ cuspR (state m i):=by
    rcases edge with z|z
    · rw [z,e];exact Or.inl (two_cusps k).1
    · have u:i=128*2^k-1:=by omega
      rw [u,e];exact Or.inr (two_cusps k).2
  obtain ⟨bp,dp,_⟩:=regular_mesh m i fit
  rw [(weights_from_state m i).1,(weights_from_state m i).2]
  rcases c with q|q <;> first | unfold cuspL at q | unfold cuspR at q
  all_goals omega

theorem step_unit_iff_weights {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {m i : ℕ} (fit : i<2^m) :
    normalizedStep f (m+1) (2*i+1)<1 ↔ 0<leftWeight m i ∧ 0<rightWeight m i := by
  have h:=balanced_step hf fit 0
  dsimp only at h
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,zero_add,one_mul] at h
  rw [and_comm,←h,lt_div_iff₀ (by positivity),normalizedStep,mul_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem coarse_returns : ∀ n:Fin 9,∀ j:Fin (2^n.val), 2≤n.val → j.val%2=1 → 2*j.val<2^n.val →
    (displacementNumerator n j<2^((Orbit.question j (2^n.val)).2-n.val) ↔ lowerReturn n j) := by
  decide +kernel

theorem lower_return_census {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n)
    (odd : j%2=1) (cap : n≤11432464) (low : 2*j<2^n) : normalizedStep f n j<1 ↔ lowerReturn n j := by
  have fit:j<2^n:=by omega
  by_cases early:n≤8
  · obtain ⟨_,_,_,val⟩:=all_numerator_code hf odd depth (by omega) fit
    rw [val,div_lt_one (by positivity)]
    exact_mod_cast coarse_returns ⟨n,by omega⟩ ⟨j,fit⟩ depth odd low
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1:=⟨n-1,by omega⟩
  let i:=j/2
  have eq:j=2*i+1:=by dsimp[i];omega
  have js:i<2^m:=by rw [pow_succ] at fit;omega
  rw [eq] at low ⊢
  rw [step_unit_iff_weights hf js]
  have late:8 ≤ m:=by omega
  constructor
  · intro p
    rcases nearby_weights_indexed late js p with s|a|a|a|a
    · right;right;right
      exact (mesh_step_census hf (by omega) cap (mid_lower s low)).1.mp ((step_unit_iff_weights hf js).mpr p)
    · left;omega
    · rw [pow_succ] at low;omega
    · rw [pow_succ] at low;omega
    · right;left;rw [pow_succ];omega
  · rintro (a|a|a|a)
    · exact positive_at_cusp late (Or.inl (by omega))
    · rw [pow_succ] at a
      exact positive_at_cusp late (Or.inr (by omega))
    · have u:=congrArg Prod.fst a;dsimp at u;omega
    · exact (step_unit_iff_weights hf js).mp (listed_bounds hf a).2.1

theorem fold_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n) (odd : j%2=1)
    (fit : j<2^n) : let u:=min j (2^n-j)
    u%2=1 ∧ 2*u<2^n ∧ normalizedStep f n j=normalizedStep f n u := by
  have pow:2^n=4*2^(n-2):=by nth_rw 1 [show n=n-2+2 by omega];rw [pow_add];ring
  by_cases lo:2*j<2^n
  · dsimp only;rw [min_eq_left (by omega)];exact ⟨odd,lo,rfl⟩
  · dsimp only;rw [min_eq_right (by omega)]
    exact ⟨by omega,by omega,congrArg (fun v=>(2:ℝ)^n*v) (mirrored_displacement hf fit.le).symm⟩

theorem global_return_census {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n j : ℕ} (depth : 2≤n)
    (odd : j%2=1) (cap : n≤11432464) (fit : j<2^n) :
    normalizedStep f n j<1 ↔ lowerReturn n (min j (2^n-j)) := by
  obtain ⟨od,lo,eq⟩:=fold_step hf depth odd fit
  rw [eq]
  exact lower_return_census hf depth od cap lo

#print axioms global_return_census
end MinkowskiSeparation.Stern

