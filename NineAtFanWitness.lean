import ReversedFanCell
open private MinkowskiLocalSlopes.Mesh.Orbit.between MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs from OrbitBracket
namespace MinkowskiSeparation.Bisection.FanDecision
open MinkowskiSeparation.Bisection MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set

private theorem reversed_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {h j:ℕ}
    (sz:j < 2^h) (sub:cell h j ⊆ cell 16 27549)
    (l:(encode (mesh h j)).2.2.1 ≤ 0) (r:(encode (mesh h j)).2.2.2 ≤ 0):
    ∃ a b:ℝ,5/12 < a ∧ a < b ∧ b < 3/7 ∧ a < f a ∧ f b < b:=by
  let a:ℝ:=(j:ℝ)/2^h
  let b:ℝ:=((j:ℝ)+1)/2^h
  have P:0 < (2:ℝ)^h:=by positivity
  have ab:a < b:=by dsimp [a,b];apply div_lt_div_of_pos_right _ P;linarith
  have ia:=sub (show a∈cell h j from ⟨le_rfl,ab.le⟩)
  have ib:=sub (show b∈cell h j from ⟨ab.le,le_rfl⟩)
  have ra:=mem_cell.mp ia
  have rb:=mem_cell.mp ib
  norm_num [Located] at ra rb
  have la:5/12 < a:=by linarith only [ra.1]
  have ub:b < 3/7:=by linarith only [rb.2]
  obtain ⟨lp,fl⟩:=mesh_value hf sz.le
  obtain ⟨rp,fr⟩:=mesh_value hf (show j+1 ≤ 2^h by omega)
  have L:((2:ℕ)^h:ℤ)*(vertex h j).1 ≤ (j:ℤ)*(vertex h j).2:=by
    change ((2^h:ℕ):ℤ)*(vertex h j).1-(j:ℤ)*(vertex h j).2 ≤ 0 at l
    exact sub_nonpos.mp l
  have R:((j:ℤ)+1)*(vertex h (j+1)).2 ≤ ((2^h:ℕ):ℤ)*(vertex h (j+1)).1:=by
    change ((j:ℤ)+1)*(vertex h (j+1)).2-((2^h:ℕ):ℤ)*(vertex h (j+1)).1 ≤ 0 at r
    exact sub_nonpos.mp r
  have lb:0 < ((vertex h j).2:ℝ):=by exact_mod_cast positive h j
  have rb':0 < ((vertex h (j+1)).2:ℝ):=by exact_mod_cast positive h (j+1)
  have ax:point h j ≤ a:=by
    apply (div_le_div_iff₀ lb P).mpr;rw [mul_comm ((vertex h j).1:ℝ)];exact_mod_cast L
  have bx:b ≤ point h (j+1):=by
    apply (div_le_div_iff₀ P rb').mpr;rw [mul_comm ((vertex h (j+1)).1:ℝ)];exact_mod_cast R
  have fa:a ≤ f a:=by
    have z:=Orbit.increasing hf lp (show a∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) ax
    rwa [fl] at z
  have fb:f b ≤ b:=by
    have v:=Orbit.increasing hf (show b∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) rp bx
    simpa only [fr,b,Nat.cast_add,Nat.cast_one] using v
  refine ⟨a,b,la,ab,ub,lt_of_le_of_ne fa ?_,lt_of_le_of_ne fb ?_⟩
  · intro eq;exact Orbit.no_left_dyadic hf (unit ia) eq.symm h j rfl
  · intro eq;apply Orbit.no_left_dyadic hf (unit ib) eq h (j+1)
    simp only [b,Nat.cast_add,Nat.cast_one]

theorem three_lower_of_reversal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (la:5/12 < a) (ab:a < b) (ub:b < 3/7) (fa:a < f a) (fb:f b < b):
    ∃ x y z:ℝ,0 < x ∧ x < y ∧ y < z ∧ z < 1/2 ∧ f x=x ∧ f y=y ∧ f z=z:=by
  obtain ⟨fl,fr⟩:=MinkowskiLocalSlopes.Mesh.Orbit.endpoint_signs hf
  obtain ⟨x,xs,fx⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by norm_num : (0:ℝ) ≤ 5/12) (by linarith : a ≤ 1) la.le fl.le fa.le
  obtain ⟨z,zs,fz⟩:=MinkowskiLocalSlopes.Mesh.Orbit.between hf (by linarith : 0 ≤ b) (by norm_num : (3/7:ℝ) ≤ 1) ub.le fb.le fr.le
  have sub:Icc a b ⊆ Icc (0:ℝ) 1:=fun t h=>⟨by linarith [h.1],by linarith [h.2]⟩
  have cont:ContinuousOn (fun t=>f t-t) (Icc a b):=(hf.1.mono sub).sub continuousOn_id
  obtain ⟨y,ys,fy⟩:=intermediate_value_Icc' ab.le cont
    (show (0:ℝ)∈Icc (f b-b) (f a-a) from ⟨sub_nonpos.mpr fb.le,sub_nonneg.mpr fa.le⟩)
  have fix:f y=y:=sub_eq_zero.mp fy
  have xa:x < a:=lt_of_le_of_ne xs.2 (by rintro rfl;linarith)
  have bz:b < z:=lt_of_le_of_ne zs.1 (by rintro rfl;linarith)
  exact ⟨x,y,z,by linarith [xs.1],xa.trans_le ys.1,ys.2.trans_lt bz,by linarith [zs.2],fx,fix,fz⟩

theorem nine_of_three {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x y z:ℝ}
    (x0:0 < x) (xy:x < y) (yz:y < z) (zu:z < 1/2) (fx:f x=x) (fy:f y=y) (fz:f z=z):
    ∃ S:Finset ℝ,S.card=9 ∧ ∀ t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t:=by
  classical
  let S:Finset ℝ:={0,x,y,z,1/2,1-z,1-y,1-x,1}
  have card:S.card=9:=by
    dsimp only [S]
    repeat' rw [Finset.card_insert_of_notMem]
    all_goals first | rfl | simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    all_goals repeat' apply And.intro
    all_goals intro bad;linarith only [x0,xy,yz,zu,bad]
  have ref:=hf.2.2.2.1
  have mid:f (1/2)=1/2:=by have h:=ref (1/2) (by norm_num);norm_num at h;linarith
  have flip (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (ft:f t=t):f (1-t)=1-t:=by rw [ref t ht,ft]
  refine ⟨S,card,?_⟩
  intro t ht
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals refine ⟨⟨by linarith,by linarith⟩,?_⟩
  all_goals first | exact hf.2.1 | exact hf.2.2.1 | exact fx | exact fy | exact fz | exact mid |
    exact flip _ ⟨by linarith,by linarith⟩ (by assumption)

theorem nine_of_envelope {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i:ℕ)
    (small:|f (medPoint n)-medPoint n| ≤ lowerEnvelope n i 0):
    ∃ S:Finset ℝ,S.card=9 ∧ ∀ t∈S,t∈Icc (0:ℝ) 1 ∧ f t=t:=by
  have hit:=(rational_envelope hf n i 0).mpr small
  obtain ⟨h,j,sz,sub,l,r⟩:=reversed_at_hit n i (by simpa only [pow_zero] using hit)
  obtain ⟨a,b,p,q,r,fa,fb⟩:=reversed_signs hf sz sub l r
  obtain ⟨x,y,z,x0,xy,yz,zu,fx,fy,fz⟩:=three_lower_of_reversal hf p q r fa fb
  exact nine_of_three hf x0 xy yz zu fx fy fz

#print axioms nine_of_envelope
end MinkowskiSeparation.Bisection.FanDecision


