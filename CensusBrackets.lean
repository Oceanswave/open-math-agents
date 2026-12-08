import CrossingCensus
import CountExceptionalGaps
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem crossing_iff (k j:ℕ) : j∈crossingEdges k ↔
    (13*2^k≤j ∧ j<14*2^k) ∧ ¬(higher (5+k) j ↔ higher (5+k) (j+1)) := by
  unfold crossingEdges
  rw [←falls_are_reversals]
  simp only [Finset.mem_union,rising,falling,Finset.mem_filter,Finset.mem_Ico]
  tauto

theorem sign_mesh {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n j:ℕ} (fit:j≤2^n):
    higher n j ↔ point n j < f (point n j) := by
  rw [(mesh_value hf fit).2]
  unfold point higher
  rw [div_lt_div_iff₀ (by exact_mod_cast positive n j : (0:ℝ)<(vertex n j).2) (by positivity)]
  norm_cast
  rw [Nat.mul_comm (vertex n j).1]

theorem seed_nonzero {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k j:ℕ)
    (lo:13*2^k≤j) (hi:j≤14*2^k) : f (point (5+k) j)≠point (5+k) j := by
  let n:=5+k
  have fit:=seed_fits k
  obtain ⟨a,b⟩:=seed_point_values k
  have l:5/12≤point n j:=a ▸ point_order lo (hi.trans fit)
  have r:point n j≤3/7:=b ▸ point_order hi fit
  have dp:0<((vertex n j).2:ℝ):=by exact_mod_cast positive n j
  unfold point at l r
  have al:0 < (vertex n j).1:=by
    exact_mod_cast (div_pos_iff_of_pos_right dp).mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<5/12) l)
  have ar:2*(vertex n j).1 < (vertex n j).2:=by
    have low:((vertex n j).1:ℝ)/(vertex n j).2<1/2:=r.trans_lt (by norm_num)
    have u:=(div_lt_div_iff₀ dp (by norm_num : (0:ℝ)<2)).mp low
    exact_mod_cast (by linarith only [u] : (2:ℝ)*(vertex n j).1<(vertex n j).2)
  intro eq
  rw [(mesh_value hf (hi.trans fit)).2] at eq
  have e:=(div_eq_div_iff (by positivity : (2:ℝ)^n≠0) dp.ne').mp (show (j:ℝ)/2^n=((vertex n j).1:ℝ)/(vertex n j).2 from eq)
  apply nonzero_vertex (hi.trans fit) al ar
  exact_mod_cast (by linarith only [e] : (j:ℝ)*(vertex n j).2=2^n*(vertex n j).1)

theorem crossing_bracket {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {k j:ℕ} (hit:j∈crossingEdges k):
    ∃ x∈Ioo (point (5+k) j) (point (5+k) (j+1)),f x=x := by
  obtain ⟨⟨lo,hi⟩,opp⟩:=(crossing_iff ..).mp hit
  have fit:=seed_fits k
  have jf:j≤2^(5+k):=by omega
  have sf:j+1≤2^(5+k):=by omega
  rw [sign_mesh hf jf,sign_mesh hf sf] at opp
  let a:=point (5+k) j
  let b:=point (5+k) (j+1)
  let g:=fun t:ℝ=>f t-t
  have ab:a<b:=strict_point_order (by omega) sf
  have fa:f a≠a:=seed_nonzero hf k j lo (by omega)
  have fb:f b≠b:=seed_nonzero hf k (j+1) (by omega) (by omega)
  have cont:ContinuousOn g (Icc a b):=(hf.1.mono (fun _ h=>⟨(mesh_value hf jf).1.1.trans h.1,h.2.trans (mesh_value hf sf).1.2⟩)).sub continuousOn_id
  have root:∃ x∈Icc a b,g x=0:=by
    by_cases s:a<f a
    · have t:f b≤b:=le_of_not_gt (fun t=>opp (iff_of_true s t))
      exact intermediate_value_Icc' ab.le cont ⟨sub_nonpos.mpr t,sub_nonneg.mpr s.le⟩
    · have t:b<f b:=by by_contra! no;exact opp (iff_of_false s (not_lt_of_ge no))
      exact intermediate_value_Icc ab.le cont ⟨sub_nonpos.mpr (le_of_not_gt s),sub_nonneg.mpr t.le⟩
  obtain ⟨x,h,e⟩:=root
  have fx:=sub_eq_zero.mp e
  have ax:a≠x:=fun eq=>fa (by rw [eq];exact fx)
  have xb:x≠b:=fun eq=>fb (by rw [←eq];exact fx)
  exact ⟨x,⟨h.1.lt_of_ne ax,h.2.lt_of_ne xb⟩,fx⟩

theorem four_per_reversal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (k:ℕ):
    ∃ W:Finset ℝ,W.card=4*(reversedEdges (5+k)).card+5 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z:=by
  classical
  let S:=crossingEdges k
  have ex (i:S):∃ x∈Ioo (point (5+k) i.val) (point (5+k) (i.val+1)),f x=x:=crossing_bracket hf i.property
  choose x mem fix using ex
  have mono:StrictMono x:=by
    intro i j lt
    have h:=(crossing_iff ..).mp j.property
    have order:=point_order (show i.val+1≤j.val by exact lt) (by have := seed_fits k;omega : j.val≤2^(5+k))
    exact (mem i).2.trans (order.trans_lt (mem j).1)
  let T:=S.attach.image x
  have sz:T.card=S.card:=by rw [Finset.card_image_of_injective _ mono.injective,Finset.card_attach]
  have good:∀ z∈T,z∈Ioo (0:ℝ) (1/2) ∧ f z=z:=by
    rintro z hz
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨⟨lo,hi⟩,_⟩:=(crossing_iff ..).mp i.property
    obtain ⟨a,b⟩:=seed_point_values k
    have fit:=seed_fits k
    have l:=point_order lo (by omega : i.val≤2^(5+k))
    have r:=point_order (by omega : i.val+1≤14*2^k) fit
    rw [a] at l
    rw [b] at r
    exact ⟨⟨(by norm_num : (0:ℝ)<5/12).trans (l.trans_lt (mem i).1),((mem i).2.trans_le r).trans (by norm_num)⟩,fix i⟩
  obtain ⟨W,szW,law⟩:=reflected_count hf T good
  change T.card=(crossingEdges k).card at sz
  rw [sz,crossing_card] at szW
  exact ⟨W,by omega,law⟩

#print axioms crossing_bracket
#print axioms four_per_reversal
end MinkowskiSeparation.MixedGrowth.Chords

