import ContactTailScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology

theorem max_support_unique {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x A B:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (irr:Irrational x) (nd:Nondyadic x) (ap:0 < A) (bp:0 < B)
    (one:IsLocalMax (fun t=>f t-A*t) x) (two:IsLocalMax (fun t=>f t-B*t) x):A=B:=by
  obtain ⟨L,first⟩:=late_affine_chart hf unit fx nd ap.le one
  obtain ⟨R,second⟩:=late_affine_chart hf unit fx nd bp.le two
  let T:=max L R
  have rec_:=nondyadic_recurrent unit.1 nd
  obtain ⟨v,mono,visit⟩:=Nat.exists_strictMono_subsequence (P:=fun m=>T ≤ m ∧ bit x m=false ∧ bit x (m+1)=true)
    (fun n=>by
      obtain ⟨j,jge,z,o⟩:=recurring_zero_one rec_ (max (n+1) T)
      exact ⟨j,by omega,by omega,z,o⟩)
  let box_ (i:ℕ):=mesh (v i) (address x (v i))
  let z (i:ℕ):=param (box_ i) x
  let g (i:ℕ):=slope (box_ i) (z i)
  have left (i:ℕ):0 < z i ∧ ray (box_ i) (z i)=x ∧ SupportingSlope.UpperLine (ordinate f) (z i) (A*g i):=
    first (v i) ((le_max_left ..).trans (visit i).1)
  have right (i:ℕ):SupportingSlope.UpperLine (ordinate f) (z i) (B*g i):=
    (second (v i) ((le_max_right ..).trans (visit i).1)).2.2
  have image (i:ℕ):ordinate f (z i)=suffixValue x (v i):=by
    have fit:address x (v i) < 2^(v i):=(fixed_interior hf unit fx nd (v i)).1
    have eq:(box_ i).m*f (ray (box_ i) (z i))=(box_ i).j+ordinate f (z i):=
      Chart.reach_conjugacy ⟨v i,_,fit,rfl⟩ f hf 1 (z i) (by norm_num) (left i).1.le (by linarith [(left i).1])
    rw [(left i).2.1,fx] at eq
    change ((2^(v i):ℕ):ℝ)*x=(((address x (v i)):ℕ):ℝ)+ordinate f (z i) at eq
    push_cast at eq
    unfold suffixValue
    linarith only [eq]
  have inject:Function.Injective z:=by
    intro i j eq
    exact mono.injective (suffix_injective irr ((image i).symm.trans ((congrArg (ordinate f) eq).trans (image j))))
  have range_ (i:ℕ):1/4 ≤ ordinate f (z i) ∧ ordinate f (z i) ≤ 1/2:=by
    rw [image]
    have c:=suffix_chart_bounds unit.1 (visit i).2.1 (visit i).2.2
    exact ⟨c.1,c.2.le⟩
  have cA (i:ℕ):1/8 ≤ A*g i ∧ A*g i ≤ 2:=compact_support_scale hf (left i).1.le (range_ i) (left i).2.2
  have cB (i:ℕ):1/8 ≤ B*g i ∧ B*g i ≤ 2:=compact_support_scale hf (left i).1.le (range_ i) (right i)
  exact le_antisymm
    (SupportingSlope.unique_supported_scale inject (fun i=>(left i).1.le) (by norm_num) bp
      (fun i=>(cB i).1) (fun i=>(cB i).2) right (fun i=>(left i).2.2))
    (SupportingSlope.unique_supported_scale inject (fun i=>(left i).1.le) (by norm_num) ap
      (fun i=>(cA i).1) (fun i=>(cA i).2) (fun i=>(left i).2.2) right)
#print axioms max_support_unique
end MinkowskiSeparation.MixedGrowth.Chords

