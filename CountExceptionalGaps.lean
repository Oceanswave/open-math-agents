import OrdinaryPointsBetween
import ExtremalExponent
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set

theorem ordinary_gaps {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℝ)
    (all:∀ x∈S,Exceptional f x):
    ∃ T:Finset ℝ,T.card=S.card+1 ∧ (∀ z∈T,OrdinaryLower f z) ∧ Disjoint S T:=by
  classical
  have preceding (x:S):∃ z,OrdinaryLower f z ∧ z < x.val ∧ ∀ u∈S,u < x.val → u < z:=by
    let J:=S.filter (fun u=>u < x.val)
    by_cases ne:J.Nonempty
    · let a:=J.max' ne
      have mem:a∈J:=J.max'_mem ne
      obtain ⟨ha,ax⟩:=Finset.mem_filter.mp mem
      obtain ⟨z,oz,az,zx⟩:=ordinary_between_exceptional hf (all a ha) (all x.val x.property) ax
      exact ⟨z,oz,zx,fun u hu ux=>(J.le_max' u (Finset.mem_filter.mpr ⟨hu,ux⟩)).trans_lt az⟩
    · obtain ⟨z,oz,zx⟩:=(ordinary_before_after hf (all x.val x.property)).1
      exact ⟨z,oz,zx,fun u hu ux=>(ne ⟨u,Finset.mem_filter.mpr ⟨hu,ux⟩⟩).elim⟩
  choose loc law using preceding
  have mono:StrictMono loc:=by
    intro a b ab
    exact (law a).2.1.trans ((law b).2.2 a.val a.property ab)
  let pre:=S.attach.image loc
  have sz:pre.card=S.card:=by
    rw [Finset.card_image_of_injective _ mono.injective,Finset.card_attach]
  have before:∀ z∈pre,OrdinaryLower f z:=by
    rintro z hz;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hz;exact (law a).1
  have last:∃ v,OrdinaryLower f v ∧ ∀ x∈S,x < v:=by
    by_cases ne:S.Nonempty
    · obtain ⟨v,ov,hv⟩:=(ordinary_before_after hf (all _ (S.max'_mem ne))).2
      exact ⟨v,ov,fun x hx=>(S.le_max' _ hx).trans_lt hv⟩
    · obtain ⟨z,_,hz,_,fz,_,ez,_,_⟩:=extremal_exponents hf
      exact ⟨z,⟨hz,fz,ez⟩,fun x hx=>(ne ⟨x,hx⟩).elim⟩
  obtain ⟨v,ov,greater⟩:=last
  have fresh:v∉pre:=by
    rintro hv
    obtain ⟨a,_,eq⟩:=Finset.mem_image.mp hv
    exact (ne_of_lt ((law a).2.1.trans (greater a.val a.property))) eq
  have allT:∀ z∈insert v pre,OrdinaryLower f z:=by
    intro z hz;rcases Finset.mem_insert.mp hz with rfl|old
    · exact ov
    · exact before _ old
  refine ⟨insert v pre,by rw [Finset.card_insert_of_notMem fresh,sz],allT,Finset.disjoint_left.mpr ?_⟩
  intro z hz hT
  have ex:=all z hz
  exact excludes_liouville ex.1.1 (allT z hT).2.2 ex.2.2

theorem reflected_count {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (L:Finset ℝ)
    (good:∀ x∈L,x∈Ioo (0:ℝ) (1/2) ∧ f x=x):∃ W:Finset ℝ,W.card=2*L.card+3 ∧
      ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z:=by
  classical
  let R:=L.image (fun x=>1-x)
  have sz:R.card=L.card:=Finset.card_image_of_injective _ (fun x y (h:1-x=1-y)=>by linarith)
  have right:∀ z∈R,z∈Ioo (1/2:ℝ) 1 ∧ f z=z:=by
    rintro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨mem,fx⟩:=good x hx
    refine ⟨⟨by linarith [mem.2],by linarith [mem.1]⟩,?_⟩
    rw [hf.2.2.2.1 x ⟨mem.1.le,by linarith [mem.2]⟩,fx]
  have dis:Disjoint L R:=Finset.disjoint_left.mpr (fun z a b=>(not_lt_of_gt (right z b).1.1) (good z a).1.2)
  let F:Finset ℝ:={0,1/2,1}
  have fc:F.card=3:=by norm_num [F]
  have mid:f (1/2)=1/2:=by have s:=hf.2.2.2.1 (1/2) (by norm_num);norm_num at s;linarith
  have df:Disjoint (L∪R) F:=by
    apply Finset.disjoint_left.mpr
    intro z hz hF
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases Finset.mem_union.mp hz with l|r
    · obtain ⟨a,b⟩:=(good z l).1
      rcases hF with rfl|rfl|rfl <;> linarith
    · obtain ⟨a,b⟩:=(right z r).1
      rcases hF with rfl|rfl|rfl <;> linarith
  refine ⟨(L∪R)∪F,?_,?_⟩
  · rw [Finset.card_union_of_disjoint df,Finset.card_union_of_disjoint dis,sz,fc];omega
  intro z hz
  rcases Finset.mem_union.mp hz with lr|v
  · rcases Finset.mem_union.mp lr with l|r
    · obtain ⟨m,fx⟩:=good z l;exact ⟨⟨m.1.le,by linarith [m.2]⟩,fx⟩
    · obtain ⟨m,fx⟩:=right z r;exact ⟨⟨by linarith [m.1],m.2.le⟩,fx⟩
  · simp only [F,Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with rfl|rfl|rfl
    · exact ⟨by norm_num,hf.2.1⟩
    · exact ⟨by norm_num,mid⟩
    · exact ⟨by norm_num,hf.2.2.1⟩

theorem four_per_exceptional {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (S:Finset ℝ)
    (all:∀ x∈S,Exceptional f x):∃ W:Finset ℝ,W.card=4*S.card+5 ∧ ∀ z∈W,z∈Icc (0:ℝ) 1 ∧ f z=z:=by
  obtain ⟨T,size,ordinary,dis⟩:=ordinary_gaps hf S all
  have good:∀ x∈S∪T,x∈Ioo (0:ℝ) (1/2) ∧ f x=x:=by
    intro x hx
    rcases Finset.mem_union.mp hx with a|b
    · exact ⟨(all x a).1,(all x a).2.1⟩
    · have k:=ordinary x b;exact ⟨⟨by linarith [k.1.1],by linarith [k.1.2]⟩,k.2.1⟩
  obtain ⟨W,card,law⟩:=reflected_count hf (S∪T) good
  rw [Finset.card_union_of_disjoint dis,size] at card
  exact ⟨W,by omega,law⟩

#print axioms four_per_exceptional
end MinkowskiSeparation.MixedGrowth

