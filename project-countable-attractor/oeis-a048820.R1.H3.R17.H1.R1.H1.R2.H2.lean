import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R2
namespace MinkowskiSeparation.FareySlopes
end MinkowskiSeparation.FareySlopes
namespace MinkowskiSeparation.Bisection.FanDecision
end MinkowskiSeparation.Bisection.FanDecision
/-! Compact rational cover and exact equivalence with absence of a downward crossing. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
end MinkowskiLocalSlopes.Mesh.Blocks.Base32
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.RunGrowth
end MinkowskiSeparation.RunGrowth
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiSeparation.Strong
end MinkowskiSeparation.Strong
namespace MinkowskiLocalSlopes.Mesh.Blocks
end MinkowskiLocalSlopes.Mesh.Blocks
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit
namespace CapturedTuple
end CapturedTuple
namespace MinkowskiLocalSlopes.Mesh
end MinkowskiLocalSlopes.Mesh
namespace MinkowskiLocalSlopes.Mesh.Orbit
end MinkowskiLocalSlopes.Mesh.Orbit
namespace MinkowskiSeparation
end MinkowskiSeparation
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Crossing
end MinkowskiSeparation.Crossing
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords

section
-- StableCrossingSplit
namespace MinkowskiSeparation.Crossing
open Set
def Stable (g:ℝ→ℝ) (a b x:ℝ):Prop:=
  x∈Ioo a b ∧ g x=0 ∧ ∃l r:ℝ,l<x ∧ x<r ∧ (∀t∈Ioo l x,0 ≤ g t) ∧ (∀t∈Ioo x r,g t ≤ 0)
theorem stable_or_split {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ} (ab:a<b)
    (positive:0<g a) (negative:g b<0):
    (∃x:ℝ,Stable g a b x) ∨ ∃u v:ℝ,a<u ∧ u<v ∧ v<b ∧ g u<0 ∧ 0<g v:=by
  classical
  by_cases split_:∃u v:ℝ,a<u ∧ u<v ∧ v<b ∧ g u<0 ∧ 0<g v
  · exact Or.inr split_
  left
  let P:=Icc a b ∩ g ⁻¹' Ioi 0
  have pa:a∈P:=⟨⟨le_rfl,ab.le⟩,positive⟩
  have non:P.Nonempty:=⟨a,pa⟩
  have bd:BddAbove P:=⟨b,fun t h=>h.1.2⟩
  let x:=sSup P
  have cl:x∈closure P:=csSup_mem_closure non bd
  have X:x∈Icc a b:=closure_minimal (fun _ h=>h.1) isClosed_Icc cl
  have lo:0 ≤ g x:=closure_minimal (t:=g ⁻¹' Ici 0) (fun t (h:t∈P)=>(show 0<g t from h.2).le) (isClosed_Ici.preimage cont) cl
  have xb:x<b:=lt_of_le_of_ne X.2 (by intro eq;rw [eq] at lo;exact (not_lt_of_ge lo) negative)
  have right:∀t∈Ioc x b,g t ≤ 0:=by
    intro t h
    by_contra! gt
    have p:t∈P:=⟨⟨X.1.trans h.1.le,h.2⟩,gt⟩
    exact (not_lt_of_ge (le_csSup bd p)) h.1
  have cx:x∈closure (Ioc x b):=by rw [closure_Ioc xb.ne];exact ⟨le_rfl,xb.le⟩
  have hi:g x ≤ 0:=closure_minimal (t:=g ⁻¹' Iic 0) (fun t h=>right t h) (isClosed_Iic.preimage cont) cx
  have ax:a<x:=lt_of_le_of_ne X.1 (by intro h;rw [←h] at hi;linarith)
  refine ⟨x,⟨ax,xb⟩,le_antisymm hi lo,a,b,ax,xb,?_,fun t h=>right t ⟨h.1,h.2.le⟩⟩
  intro t h
  by_contra! neg
  obtain ⟨v,V,tv⟩:=exists_lt_of_lt_csSup non h.2
  have vb:v<b:=lt_of_le_of_ne V.1.2 (by intro eq;have pv:0<g v:=V.2;rw [eq] at pv;linarith)
  exact split_ ⟨t,v,h.1,tv,vb,neg,V.2⟩
end MinkowskiSeparation.Crossing
end

section
-- CountableStableCrossing
namespace MinkowskiSeparation.Crossing
open Set
structure DownBox (g:ℝ→ℝ) (a b:ℝ) where
  l:ℝ
  r:ℝ
  lo:a ≤ l
  hi:r ≤ b
  lt:l<r
  pos:0<g l
  neg:g r<0
theorem avoid_one {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ}
    (none:¬∃x,Stable g a b x) (w:DownBox g a b) (z:ℝ):
    ∃v:DownBox g a b,Icc v.l v.r⊆Icc w.l w.r ∧ z∉Icc v.l v.r:=by
  rcases stable_or_split cont w.lt w.pos w.neg with ⟨x,s,F,l,r,L,R,P,N⟩|⟨u,v,lu,uv,vr,nu,pv⟩
  · exact (none ⟨x,⟨w.lo.trans_lt s.1,s.2.trans_le w.hi⟩,F,l,r,L,R,P,N⟩).elim
  · by_cases left:z ≤ u
    · refine ⟨⟨v,w.r,w.lo.trans (lu.trans uv).le,w.hi,vr,pv,w.neg⟩,?_,?_⟩
      · exact Icc_subset_Icc (lu.trans uv).le le_rfl
      · intro X;exact (not_le_of_gt (left.trans_lt uv)) X.1
    · refine ⟨⟨w.l,u,w.lo,(uv.trans vr).le.trans w.hi,lu,w.pos,nu⟩,?_,?_⟩
      · exact Icc_subset_Icc le_rfl (uv.trans vr).le
      · exact fun X=>left X.2
theorem countable_zeros_stable {g:ℝ→ℝ} (cont:Continuous g) {a b:ℝ}
    (ab:a<b) (pa:0<g a) (nb:g b<0) (count:(Icc a b ∩ g ⁻¹' {0}).Countable):
    ∃x,Stable g a b x:=by
  classical
  by_contra no
  obtain ⟨e,all_⟩:=countable_iff_exists_subset_range.mp count
  let choose_ (w:DownBox g a b) (n:ℕ):DownBox g a b:=Classical.choose (avoid_one cont no w (e n))
  have pick (w:DownBox g a b) (n:ℕ):Icc (choose_ w n).l (choose_ w n).r⊆Icc w.l w.r ∧
      e n∉Icc (choose_ w n).l (choose_ w n).r:=Classical.choose_spec (avoid_one cont no w (e n))
  let seq:ℕ→DownBox g a b:=Nat.rec ⟨a,b,le_rfl,le_rfl,ab,pa,nb⟩ (fun n w=>choose_ w n)
  let K:=fun n=>Icc (seq n).l (seq n).r ∩ g ⁻¹' {0}
  have nested (n:ℕ):K (n+1)⊆K n:=fun _ h=>⟨(pick (seq n) n).1 h.1,h.2⟩
  have non (n:ℕ):(K n).Nonempty:=by
    let W:=seq n
    obtain ⟨y,win,F⟩:=intermediate_value_Icc' W.lt.le cont.continuousOn ⟨W.neg.le,W.pos.le⟩
    exact ⟨y,win,F⟩
  have closed (n:ℕ):IsClosed (K n):=isClosed_Icc.inter (isClosed_singleton.preimage cont)
  have compact:IsCompact (K 0):=isCompact_Icc.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨x,X⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K nested non compact closed
  have X0:x∈Icc a b ∩ g ⁻¹' {0}:=mem_iInter.mp X 0
  obtain ⟨j,eq⟩:=all_ X0
  have B:=(mem_iInter.mp X (j+1)).1
  exact (pick (seq j) j).2 (eq ▸ B)
end MinkowskiSeparation.Crossing
end

section
-- CapturedTuple
namespace CapturedTuple
open Set OMA.S_oeis_a048820
lemma minkRange {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1 := by
  have low (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx0 hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]; field_simp; ring
    simpa only [he] using hf.2.2.2.2 t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hf.1
  have mx := isMaxOn_iff.mp hm'
  have hle1 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
    suffices h : f m ≤ 1 from fun x hx => (mx x hx).trans h
    by_cases hh : m ≤ 1 / 2
    · obtain ⟨t, ht, he⟩ := low m hm.1 hh
      linarith [mx t ht]
    · obtain ⟨t, ht, he⟩ := low (1 - m) (by linarith [hm.2]) (by linarith)
      have hmst := mx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith [hf.2.2.2.1 m hm, hf.2.2.2.1 t ht]
  intro x hx
  have h1 := hle1 x hx
  have h2 := hle1 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hs := hf.2.2.2.1 x hx
  exact ⟨by linarith, h1⟩
abbrev Cell := ℕ × ℕ × ℕ × ℕ × ℕ
def left (u : Cell) : Cell := ⟨u.1,u.2.1,u.1+u.2.2.1,u.2.1+u.2.2.2.1,2*u.2.2.2.2⟩
def right (u : Cell) : Cell := ⟨u.1+u.2.2.1,u.2.1+u.2.2.2.1,u.2.2.1,u.2.2.2.1,2*u.2.2.2.2+1⟩
def encodes (f : ℝ → ℝ) (x : ℝ) (n : ℕ) (u : Cell) : Prop :=
  0<u.2.1 ∧ 0<u.2.2.2.1 ∧ u.1≤u.2.1 ∧ u.2.2.1≤u.2.2.2.1 ∧ u.1*u.2.2.2.1≤u.2.1*u.2.2.1 ∧
  ∃ z ∈ Icc (0:ℝ) 1,
    (1-z)*((u.1:ℝ)-x*u.2.1)+z*((u.2.2.1:ℝ)-x*u.2.2.2.1)=0 ∧
    (2:ℝ)^n*f x = u.2.2.2.2 + f z
theorem splitParam (f : ℝ → ℝ) (hf : IsMinkowskiQuestionMark f)
    (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    (∃ t ∈ Icc (0:ℝ) 1, z*(1+t)=t ∧ 2*f z=f t) ∨
    (∃ t ∈ Icc (0:ℝ) 1, z*(2-t)=1 ∧ 2*f z=1+f t) := by
  have lower (v : ℝ) (h : v ∈ Icc (0:ℝ) (1/2)) :
      ∃ t ∈ Icc (0:ℝ) 1, v*(1+t)=t ∧ 2*f v=f t := by
    have hpos : 0<1-v := by linarith [h.2]
    let t := v/(1-v)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 hpos.le,
      (div_le_one hpos).2 (by linarith [h.2])⟩
    have mult : t*(1-v)=v := div_mul_cancel₀ _ hpos.ne'
    have prod : v*(1+t)=t := by nlinarith
    have back : t/(1+t)=v := (div_eq_iff (by linarith [ht.1])).2 prod.symm
    have hv := hf.2.2.2.2 t ht
    rw [back] at hv
    exact ⟨t,ht,prod,by linarith⟩
  by_cases h : z≤1/2
  · exact Or.inl (lower z ⟨hz.1,h⟩)
  · obtain ⟨t,ht,prod,value⟩ := lower (1-z) ⟨by linarith [hz.2],by linarith⟩
    exact Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,
      by nlinarith,by linarith [hf.2.2.2.1 z hz,hf.2.2.2.1 t ht]⟩
theorem refineCell {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {x : ℝ} {n : ℕ} {u : Cell} (h : encodes f x n u) :
    encodes f x (n+1) (left u) ∨ encodes f x (n+1) (right u) := by
  obtain ⟨hb,hd,ha,hc,ordered,z,hz,bal,value⟩ := h
  rcases splitParam f hf z hz with ⟨t,ht,prod,out⟩|⟨t,ht,prod,out⟩
  · left
    refine ⟨hb,by dsimp [left];omega,ha,Nat.add_le_add ha hc,?_,t,ht,?_,?_⟩
    · dsimp [left]; nlinarith
    · dsimp [left]; push_cast
      linear_combination (1+t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [left]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
  · right
    refine ⟨by dsimp [right];omega,hd,Nat.add_le_add ha hc,hc,?_,t,ht,?_,?_⟩
    · dsimp [right]; nlinarith
    · dsimp [right]; push_cast
      linear_combination (2-t)*bal + ((u.1:ℝ)-x*u.2.1-((u.2.2.1:ℝ)-x*u.2.2.2.1))*prod
    · dsimp [right]; push_cast; rw [pow_succ]
      linear_combination 2*value + out
theorem bounds {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {u : Cell}
    (h : encodes f x n u) : (u.1:ℝ) ≤ x*u.2.1 ∧ x*u.2.2.2.1 ≤ u.2.2.1 := by
  obtain ⟨hb,hd,_,_,order,z,hz,eq,_⟩ := h
  have bp : 0 < (u.2.1:ℝ) := by exact_mod_cast hb
  have dp : 0 < (u.2.2.2.1:ℝ) := by exact_mod_cast hd
  have ord : (u.1:ℝ)*u.2.2.2.1 ≤ (u.2.1:ℝ)*u.2.2.1 := by exact_mod_cast order
  let l : ℝ := u.1-x*u.2.1
  let r : ℝ := u.2.2.1-x*u.2.2.2.1
  have ord' : u.2.2.2.1*l ≤ u.2.1*r := by dsimp [l,r]; nlinarith
  have avg : (1-z)*l+z*r=0 := eq
  have z0 := hz.1
  have z1 := hz.2
  constructor
  · by_contra! lt
    have lp : 0<l := sub_pos.mpr lt
    have rp : 0<r := pos_of_mul_pos_right ((mul_pos dp lp).trans_le ord') bp.le
    by_cases zero : z=0
    · subst z; simp at avg; linarith
    · nlinarith [mul_pos (lt_of_le_of_ne z0 (Ne.symm zero)) rp, mul_nonneg (sub_nonneg.mpr z1) lp.le]
  · by_contra! lt
    have rn : r<0 := sub_neg.mpr lt
    have ln : l<0 := neg_of_mul_neg_right (ord'.trans_lt (mul_neg_of_pos_of_neg bp rn)) dp.le
    by_cases one : z=1
    · subst z; simp at avg; linarith
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne z1 one)) ln,
        mul_nonpos_of_nonneg_of_nonpos z0 rn.le]
end CapturedTuple
open CapturedTuple OMA.S_oeis_a048820
end

section
-- DyadicMesh
namespace MinkowskiLocalSlopes.Mesh
open Set OMA.S_oeis_a048820
abbrev Frac := ℕ×ℕ
def add (v w : Frac) : Frac := (v.1+w.1,v.2+w.2)
def vertex : ℕ→ℕ→Frac
  | 0,j=>if j=0 then (0,1) else (1,1)
  | n+1,j=>if j%2=0 then vertex n (j/2) else add (vertex n (j/2)) (vertex n (j/2+1))
theorem even_vertex (n j : ℕ) : vertex (n+1) (2*j)=vertex n j := by simp [vertex]
theorem odd_vertex (n j : ℕ) : vertex (n+1) (2*j+1)=add (vertex n j) (vertex n (j+1)) := by
  have div : (2*j+1)/2=j := by omega
  simp [vertex,div,Nat.add_mod]
def cell (n j : ℕ) : CapturedTuple.Cell :=
  ((vertex n j).1,(vertex n j).2,(vertex n (j+1)).1,(vertex n (j+1)).2,j)
theorem left_child (n j : ℕ) : CapturedTuple.left (cell n j)=cell (n+1) (2*j) := by
  simp [cell,CapturedTuple.left,even_vertex,odd_vertex,add]
theorem right_child (n j : ℕ) : CapturedTuple.right (cell n j)=cell (n+1) (2*j+1) := by
  have id : 2*j+1+1=2*(j+1) := by omega
  simp [cell,CapturedTuple.right,even_vertex,odd_vertex,id,add]
theorem cover {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,CapturedTuple.encodes f x n (cell n j) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,by
      change CapturedTuple.encodes f x 0 (0,1,1,1,0)
      refine ⟨by decide,by decide,by decide,by decide,by decide,x,hx,?_,?_⟩ <;> simp <;> ring⟩
  | succ n ih =>
    obtain ⟨j,lt,enc⟩:=ih
    rcases CapturedTuple.refineCell hf enc with lo|hi
    · exact ⟨2*j,by rw [pow_succ];omega,left_child n j ▸ lo⟩
    · exact ⟨2*j+1,by rw [pow_succ];omega,right_child n j ▸ hi⟩
theorem positive (n j : ℕ) : 0<(vertex n j).2 := by
  induction n generalizing j with
  | zero=>simp [vertex];split <;> decide
  | succ n ih=>
    rw [vertex];split
    · exact ih _
    · exact add_pos (ih _) (ih _)
theorem oriented (n j : ℕ) (lt : j<2^n) :
    (vertex n j).2*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using lt
          subst j;decide
  | succ n ih=>
    have bound : j/2<2^n := by rw [pow_succ] at lt;omega
    have det:=ih (j/2) bound
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have j0 : j=2*(j/2) := by omega
      have j1 : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (odd_vertex n _),(congrArg (vertex (n+1)) j0).trans (even_vertex n _)]
      simp only [add];nlinarith only [det]
    · have j0 : j=2*(j/2)+1 := by omega
      have j1 : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) j1).trans (even_vertex n _),(congrArg (vertex (n+1)) j0).trans (odd_vertex n _)]
      simp only [add];nlinarith only [det]
noncomputable def point (n j : ℕ) : ℝ := (vertex n j).1/(vertex n j).2
theorem width (n j : ℕ) (lt : j<2^n) :
    point n (j+1)-point n j=1/((vertex n j).2*(vertex n (j+1)).2:ℝ) := by
  have h : ((vertex n j).2:ℝ)*(vertex n (j+1)).1=(vertex n j).1*(vertex n (j+1)).2+1 := by exact_mod_cast oriented n j lt
  have a : ((vertex n j).2:ℝ)≠0 := by exact_mod_cast (positive n j).ne'
  have b : ((vertex n (j+1)).2:ℝ)≠0 := by exact_mod_cast (positive n (j+1)).ne'
  unfold point
  field_simp [a,b]
  linarith
theorem locate {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (n : ℕ) :
    ∃ j<2^n,point n j≤x ∧ x≤point n (j+1) ∧ (j:ℝ)≤(2:ℝ)^n*f x ∧ (2:ℝ)^n*f x≤j+1 := by
  obtain ⟨j,lt,enc⟩:=cover hf hx n
  obtain ⟨lo,hi⟩:=CapturedTuple.bounds enc
  obtain ⟨_,_,_,_,_,w,hw,_,e⟩:=enc
  obtain ⟨wl,wr⟩:=CapturedTuple.minkRange hf w hw
  change (2:ℝ)^n*f x=j+f w at e
  have bp : 0<((vertex n j).2:ℝ) := by exact_mod_cast positive n j
  have dp : 0<((vertex n (j+1)).2:ℝ) := by exact_mod_cast positive n (j+1)
  exact ⟨j,lt,(div_le_iff₀ bp).mpr lo,(le_div_iff₀ dp).mpr hi,by linarith,by linarith⟩
end MinkowskiLocalSlopes.Mesh
end

section
-- DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem ordered (n : ℕ) {j k : ℕ} (jk : j≤k) (kb : k≤2^n) : point n j≤point n k := by
  induction k with
  | zero=>have h : j=0 := by omega
          simp [h]
  | succ k ih=>
    rcases Nat.eq_or_lt_of_le jk with rfl|lt
    · rfl
    · have pos : 0<(1:ℝ)/((vertex n k).2*(vertex n (k+1)).2:ℝ) := by
        have a : (0:ℝ)<(vertex n k).2 := by exact_mod_cast positive n k
        have b : (0:ℝ)<(vertex n (k+1)).2 := by exact_mod_cast positive n (k+1)
        exact div_pos zero_lt_one (mul_pos a b)
      have w:=width n k (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith)
theorem increasing {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) : MonotoneOn f (Icc (0:ℝ) 1) := by
  intro a ha b hb le
  rcases le.eq_or_lt with rfl|lt
  · rfl
  by_contra! down
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (2/(f a-f b)) (show (1:ℝ)<2 by norm_num)
  have gap:= (div_lt_iff₀ (sub_pos.mpr down)).mp hn
  obtain ⟨j,jb,aj,_,_,high⟩:=locate hf ha n
  obtain ⟨k,_,_,bk,low,_⟩:=locate hf hb n
  have ranks : (k:ℝ)+1<j := by linarith
  have ord : k+1≤j := by exact_mod_cast ranks.le
  exact (not_le.mpr lt) (bk.trans ((ordered n ord jb.le).trans aj))
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- DyadicFiber
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem den_sum (n j : ℕ) (jb : j<2^n) : n+2≤(vertex n j).2+(vertex n (j+1)).2 := by
  induction n generalizing j with
  | zero=>have z : j=0 := by simpa using jb
          subst j;decide
  | succ n ih=>
    have under : j/2<2^n := by rw [pow_succ] at jb;omega
    have prev:=ih (j/2) under
    have pl:=positive n (j/2)
    have pr:=positive n (j/2+1)
    rcases Nat.mod_two_eq_zero_or_one j with h|h
    · have z : j=2*(j/2) := by omega
      have z' : j+1=2*(j/2)+1 := by omega
      rw [(congrArg (vertex (n+1)) z').trans (odd_vertex n _),(congrArg (vertex (n+1)) z).trans (even_vertex n _)]
      dsimp [add];omega
    · have z : j=2*(j/2)+1 := by omega
      have z' : j+1=2*(j/2+1) := by omega
      rw [(congrArg (vertex (n+1)) z').trans (even_vertex n _),(congrArg (vertex (n+1)) z).trans (odd_vertex n _)]
      dsimp [add];omega
theorem narrow (n j : ℕ) (jb : j<2^n) : point n (j+1)-point n j≤1/((n:ℝ)+1) := by
  have a:=positive n j
  have b:=positive n (j+1)
  have s:=den_sum n j jb
  have h : n+1≤(vertex n j).2*(vertex n (j+1)).2 := by
    have p:=Nat.zero_le (((vertex n j).2-1)*((vertex n (j+1)).2-1))
    have eq1 : (vertex n j).2=(vertex n j).2-1+1 := by omega
    have eq2 : (vertex n (j+1)).2=(vertex n (j+1)).2-1+1 := by omega
    calc
      n+1 ≤ ((vertex n j).2-1)+((vertex n (j+1)).2-1)+1 := by omega
      _ ≤ ((vertex n j).2-1+1)*((vertex n (j+1)).2-1+1) := by nlinarith only [p]
      _ = _ := congrArg₂ Nat.mul eq1.symm eq2.symm
  rw [width n j jb]
  gcongr
  exact_mod_cast h
theorem inherited (m k t : ℕ) : point (m+t) (2^t*k)=point m k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    have eq : 2^(t+1)*k=2*(2^t*k) := by ring
    change point (m+t+1) (2^(t+1)*k)=_
    rw [eq]
    simpa only [point,even_vertex] using ih
theorem dyadic_fiber {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ} (hx : x∈Icc (0:ℝ) 1)
    (m k : ℕ) (val : f x=(k:ℝ)/2^m) : x=point m k := by
  have all (s : ℕ) : |x-point m k|≤1/((m+s:ℕ)+1:ℝ) := by
    obtain ⟨j,jb,low,hi,yl,yr⟩:=locate hf hx (m+s)
    have scale : (2:ℝ)^(m+s)*f x=(2^s*k:ℕ) := by rw [val,pow_add];push_cast;field_simp
    rw [scale] at yl yr
    have p : j≤2^s*k := by exact_mod_cast yl
    have q : 2^s*k≤j+1 := by exact_mod_cast yr
    have w:=narrow (m+s) j jb
    rw [←inherited m k s]
    rcases (show 2^s*k=j ∨ 2^s*k=j+1 by omega) with eq|eq
    · rw [eq,abs_of_nonneg (sub_nonneg.mpr low)];linarith
    · rw [eq,abs_of_nonpos (sub_nonpos.mpr hi)];linarith
  by_contra ne
  have pos : 0 < |x-point m k| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨s,lt⟩:=exists_nat_gt (1 / |x-point m k|)
  have sep:=(div_lt_iff₀ pos).mp lt
  have den : 0<((m+s:ℕ):ℝ)+1 := by positivity
  have small:=(le_div_iff₀ den).mp (all s)
  push_cast at small
  nlinarith only [small,sep,mul_nonneg (Nat.cast_nonneg m) pos.le,pos]
theorem small_denom (n j : ℕ) (lim : j≤2^(n+2)) : (vertex (n+2) j).2<2^(n+2) := by
  induction n generalizing j with
  | zero=>have hj : j≤4 := lim
          interval_cases j <;> decide
  | succ n ih=>
    have lim' : j≤2^(n+2)*2 := by simpa only [show n+1+2=n+2+1 by omega,pow_succ (n:=n+2)] using lim
    have a:=ih (j/2) (by omega)
    change (vertex (n+2+1) j).2<2^(n+2+1)
    rw [vertex,pow_succ]
    split
    · omega
    · rename_i h
      have b:=ih (j/2+1) (by omega)
      dsimp [add];omega
theorem no_dyadic_fixed {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {m k : ℕ} (two : 2 ≤ m)
    (odd : k%2=1) (lim : k≤2^m) : f ((k:ℝ)/2^m)≠(k:ℝ)/2^m := by
  intro fixed
  have den : (0:ℝ)<2^m := by positivity
  have mem : (k:ℝ)/2^m∈Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one den).mpr (by exact_mod_cast lim)⟩
  have eq:=dyadic_fiber hf mem m k fixed
  have vp : (0:ℝ)<(vertex m k).2 := by exact_mod_cast positive m k
  have cross:= (div_eq_div_iff den.ne' vp.ne').mp eq
  have integral : k*(vertex m k).2=(vertex m k).1*2^m := by exact_mod_cast cross
  have cop : Nat.Coprime (2^m) k := (Nat.coprime_two_left.mpr (by exact Nat.odd_iff.mpr odd)).pow_left m
  have dvd : 2^m∣k*(vertex m k).2 := integral ▸ dvd_mul_left _ _
  have lead := Nat.le_of_dvd (positive m k) (cop.dvd_of_dvd_mul_left dvd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le two
  have hi:=small_denom n k (by simpa only [Nat.add_comm n 2] using lim)
  rw [Nat.add_comm n 2] at hi
  omega
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- SeparationMesh
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving Repr, DecidableEq
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_left (n i : ℕ) : mesh (n+1) (2*i)=(mesh n i).left := by
  simp [mesh,Box.left,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_right (n i : ℕ) : mesh (n+1) (2*i+1)=(mesh n i).right := by
  have e : 2*i+1+1=2*(i+1):=by omega
  simp [mesh,Box.right,e,even_vertex,odd_vertex,add,pow_succ,Nat.mul_comm 2 (2^n)]
theorem mesh_value {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (hi : i≤2^n) :
    point n i∈Icc (0:ℝ) 1 ∧ f (point n i)=(i:ℝ)/2^n := by
  have bound : (i:ℝ)≤2^n:=by exact_mod_cast hi
  have ordinate : (i:ℝ)/2^n∈Icc (f 0) (f 1):=by
    rw [hf.2.1,hf.2.2.1]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr bound⟩
  obtain ⟨z,hz,h⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hf.1 ordinate
  have e:=Orbit.dyadic_fiber hf hz n i h
  rw [e] at hz h
  exact ⟨hz,h⟩
end MinkowskiSeparation
end

section
-- CenteredItinerary
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def Located (n i:ℕ) (z:ℝ) := (i:ℝ) ≤ (2:ℝ)^n*z ∧ (2:ℝ)^n*z ≤ i+1
end MinkowskiSeparation.CenterGrowth
end

section
-- NontrivialFixedIrrational
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set OMA.S_oeis_a048820
theorem no_left_dyadic {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (m k : ℕ) : x≠(k:ℝ)/2^m := by
  induction m generalizing k with
  | zero=>
    intro h
    have eq : x=(k:ℝ):=by simpa using h
    have a : (0:ℝ)<k:=eq ▸ hx.1
    have b : (k:ℝ)<1:=by linarith [hx.2]
    have a' : 0<k:=by exact_mod_cast a
    have b' : k<1:=by exact_mod_cast b
    omega
  | succ m ih=>
    intro h
    rcases Nat.mod_two_eq_zero_or_one k with even|odd
    · apply ih (k/2)
      have twice : k=2*(k/2):=by omega
      have cast : (k:ℝ)=2*(k/2:ℕ):=by exact_mod_cast twice
      rw [h,cast,pow_succ]
      field_simp
    · have lim : k≤2^(m+1) := by
        have less : (k:ℝ)/2^(m+1)<1 := h ▸ (show x<1 by linarith [hx.2])
        exact_mod_cast ((div_lt_one (by positivity)).mp less).le
      have two : 2 ≤ m+1 := by
        by_contra! bad
        have z : m=0:=by omega
        rw [z] at h
        norm_num at h
        have low : (0:ℝ)<k:=by linarith [hx.1]
        have high : (k:ℝ)<1:=by linarith [hx.2]
        have low' : 0<k:=by exact_mod_cast low
        have high' : k<1:=by exact_mod_cast high
        omega
      exact no_dyadic_fixed hf two odd lim (h ▸ fx)
end MinkowskiLocalSlopes.Mesh.Orbit
end

section
-- CompactCellExclusion
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def cell (n i:ℕ) : Set ℝ := Icc ((i:ℝ)/2^n) (((i:ℝ)+1)/2^n)
theorem mem_cell {n i:ℕ} {z:ℝ} : z∈cell n i ↔ Located n i z:=by
  have pos:0<(2:ℝ)^n:=by positivity
  change _ ≤ z ∧ z ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm z]
end MinkowskiSeparation.Bisection
end

section
-- SignedBisection
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
def takeLeft (s:Box) : Prop := 2*s.m*(s.a+s.c) ≤ (2*s.j+1)*(s.b+s.d)
instance (s:Box) : Decidable (takeLeft s):=by unfold takeLeft;infer_instance
def path : ℕ→Box
  | 0=>⟨520,1237,293,697,27549,65536⟩
  | n+1=>let s:=path n; if takeLeft s then s.left else s.right
def sibling (n:ℕ) := let s:=path n; if takeLeft s then 2*s.j+1 else 2*s.j
def bracket (n:ℕ) := cell (16+n) (path n).j
def discarded (n:ℕ) := cell (16+n+1) (sibling n)
theorem shape (n:ℕ) : path n=mesh (16+n) (path n).j ∧ (path n).j<2^(16+n):=by
  induction n with
  | zero=>exact ⟨by decide +kernel,by decide⟩
  | succ n ih=>
    let s:=path n
    have eq:s=mesh (16+n) s.j:=ih.1
    have size:s.j<2^(16+n):=ih.2
    change (if takeLeft s then s.left else s.right)=mesh (16+n+1) (if takeLeft s then s.left else s.right).j ∧
      (if takeLeft s then s.left else s.right).j<2^(16+n+1)
    split
    · change s.left=mesh (16+n+1) (2*s.j) ∧ 2*s.j<2^(16+n+1)
      rw [mesh_left,←eq,pow_succ];exact ⟨rfl,by omega⟩
    · change s.right=mesh (16+n+1) (2*s.j+1) ∧ 2*s.j+1<2^(16+n+1)
      rw [mesh_right,←eq,pow_succ];exact ⟨rfl,by omega⟩
def signed (s:Box) := s.j*s.b ≤ s.m*s.a ∧ s.m*s.c ≤ (s.j+1)*s.d
theorem signs (n:ℕ) : signed (path n):=by
  induction n with
  | zero=>unfold signed;decide +kernel
  | succ n ih=>
    let s:=path n
    obtain ⟨l,r⟩:=ih
    change s.j*s.b ≤ s.m*s.a at l
    change s.m*s.c ≤ (s.j+1)*s.d at r
    change signed (if takeLeft s then s.left else s.right)
    split <;> rename_i test
    · exact ⟨by dsimp [Box.left];nlinarith only [l],test⟩
    · exact ⟨(le_of_not_ge test),by dsimp [Box.right];nlinarith only [r]⟩
theorem children (n i:ℕ) : cell (n+1) (2*i) ∪ cell (n+1) (2*i+1)=cell n i:=by
  ext z
  simp only [mem_union,mem_cell,Located,pow_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  constructor
  · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> nlinarith only [l,r]
  · rintro ⟨l,r⟩
    by_cases mid:2*((2:ℝ)^n*z) ≤ 2*i+1
    · left;constructor <;> nlinarith only [l,r,mid]
    · right;constructor <;> nlinarith only [l,r,mid]
theorem split_union (n:ℕ):bracket (n+1) ∪ discarded n=bracket n:=by
  change cell (16+n+1) (if takeLeft (path n) then (path n).left else (path n).right).j ∪
    cell (16+n+1) (if takeLeft (path n) then 2*(path n).j+1 else 2*(path n).j)=_
  by_cases h:takeLeft (path n)
  · simpa only [if_pos h,Box.left,bracket] using children (16+n) (path n).j
  · simpa only [if_neg h,Box.right,bracket,union_comm] using children (16+n) (path n).j
theorem nested (n:ℕ) : bracket (n+1)⊆bracket n:=fun _ hz=>split_union n ▸ Or.inl hz
theorem seed (n:ℕ) : bracket n⊆cell 16 27549:=
  (antitone_nat_of_succ_le (f:=bracket) nested) (Nat.zero_le n)
theorem unit {z:ℝ} (win:z∈cell 16 27549) : z∈Ioo (0:ℝ) (1/2):=by
  have h:=mem_cell.mp win;norm_num [Located] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩
end MinkowskiSeparation.Bisection
end

section
-- CanonicalCrossingGeometry
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820 Set
open MinkowskiSeparation.FareySlopes
open MinkowskiSeparation.Bisection.FanDecision
noncomputable def lowEnd (n:ℕ):ℝ:=((path n).j:ℝ)/2^(16+n)
noncomputable def highEnd (n:ℕ):ℝ:=(((path n).j:ℝ)+1)/2^(16+n)
theorem endpoint_crossing {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n:ℕ):
    f (lowEnd n) < lowEnd n ∧ highEnd n < f (highEnd n):=by
  let N:=16+n
  let j:=(path n).j
  obtain ⟨eq,sz⟩:=shape n
  have ss:=signs n
  rw [eq] at ss
  obtain ⟨l,r⟩:=ss
  change j*(vertex N j).2 ≤ 2^N*(vertex N j).1 at l
  change 2^N*(vertex N (j+1)).1 ≤ (j+1)*(vertex N (j+1)).2 at r
  have P:0<(2:ℝ)^N:=by positivity
  have A:0<((vertex N j).2:ℝ):=by exact_mod_cast positive N j
  have B:0<((vertex N (j+1)).2:ℝ):=by exact_mod_cast positive N (j+1)
  have left:lowEnd n ≤ point N j:=by
    apply (div_le_div_iff₀ P A).mpr
    rw [mul_comm ((vertex N j).1:ℝ)];exact_mod_cast l
  have right:point N (j+1) ≤ highEnd n:=by
    apply (div_le_div_iff₀ B P).mpr
    rw [mul_comm ((vertex N (j+1)).1:ℝ)];exact_mod_cast r
  have order:lowEnd n ≤ highEnd n:=by dsimp [lowEnd,highEnd];gcongr;linarith
  have la:=unit (seed n (show lowEnd n∈bracket n from ⟨le_rfl,order⟩))
  have hb:=unit (seed n (show highEnd n∈bracket n from ⟨order,le_rfl⟩))
  change j < 2^N at sz
  obtain ⟨lp,fl⟩:=mesh_value hf sz.le
  obtain ⟨rp,fr⟩:=mesh_value hf (show j+1 ≤ 2^N by omega)
  have first:=Orbit.increasing hf (show lowEnd n∈Icc (0:ℝ) 1 from ⟨la.1.le,by linarith [la.2]⟩) lp left
  have last:=Orbit.increasing hf rp (show highEnd n∈Icc (0:ℝ) 1 from ⟨hb.1.le,by linarith [hb.2]⟩) right
  rw [fl] at first
  rw [fr,Nat.cast_add,Nat.cast_one] at last
  refine ⟨lt_of_le_of_ne first ?_,lt_of_le_of_ne last ?_⟩
  · intro same;exact Orbit.no_left_dyadic hf la same N j rfl
  · intro same;apply Orbit.no_left_dyadic hf hb same.symm N (j+1);simp only [highEnd,j,N,Nat.cast_add,Nat.cast_one]
theorem canonical_both_signs {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (fx:f x=x)
    (hx:∀ n,x∈bracket n) {ε:ℝ} (ep:0 < ε):
    ∃ a b:ℝ,x-ε < a ∧ a < x ∧ x < b ∧ b < x+ε ∧ f a < a ∧ b < f b:=by
  obtain ⟨n,small⟩:=pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ) < 2)
  have P:0 < (2:ℝ)^(16+n):=by positivity
  have bigger:(2:ℝ)^n ≤ 2^(16+n):=pow_le_pow_right₀ (by norm_num) (by omega)
  have thin:1/(2:ℝ)^(16+n) < ε:=(div_lt_iff₀ P).mpr (by linarith only [(div_lt_iff₀ ep).mp (small.trans_le bigger)])
  have dist:highEnd n-lowEnd n=1/(2:ℝ)^(16+n):=by dsimp [lowEnd,highEnd];ring
  have loc:lowEnd n ≤ x ∧ x ≤ highEnd n:=hx n
  obtain ⟨l,r⟩:=endpoint_crossing hf n
  have lo:lowEnd n < x:=lt_of_le_of_ne loc.1 (by intro e;rw [e,fx] at l;exact lt_irrefl _ l)
  have hi:x < highEnd n:=lt_of_le_of_ne loc.2 (by intro e;rw [←e,fx] at r;exact lt_irrefl _ r)
  exact ⟨_,_,by linarith only [dist,thin,hi],lo,hi,by linarith only [dist,thin,lo],l,r⟩
end MinkowskiSeparation.Bisection
end

section
-- TangentContactBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology
theorem point_order {n a b:ℕ} (ab:a≤b) (bound:b≤2^n):point n a≤point n b:=by
  induction b,ab using Nat.le_induction with
  | base=>rfl
  | succ j _ ih=>
    apply (ih (by omega)).trans
    have h:=width n j (by omega)
    have zero:(0:ℝ)≤1/((vertex n j).2*(vertex n (j+1)).2:ℝ):=by positivity
    linarith only [h,zero]
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
def reversedRow:Prop:=∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1
theorem vertex_comparison {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (n i j:ℕ) (si:i ≤ 2^n) (sj:j ≤ 2^n):
    (5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n j).1 < 3*(vertex n j).2 ∧
     2^n*(vertex n i).1 < i*(vertex n i).2 ∧ j*(vertex n j).2 < 2^n*(vertex n j).1) ↔
    (5/12 < point n i ∧ point n j < 3/7 ∧ point n i < f (point n i) ∧ f (point n j) < point n j):=by
  rw [(mesh_value hf si).2,(mesh_value hf sj).2]
  have dp (v:ℕ):0 < ((vertex n v).2:ℝ):=by exact_mod_cast positive n v
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ)<12) (dp i),div_lt_div_iff₀ (dp j) (by norm_num : (0:ℝ)<7),
    div_lt_div_iff₀ (dp i) (by positivity : 0 < (2:ℝ)^n),div_lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n) (dp j)]
  norm_cast
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨by simpa only [Nat.mul_comm] using a,by simpa only [Nat.mul_comm] using b,by simpa only [Nat.mul_comm] using c,by simpa only [Nat.mul_comm] using d⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- AdjacentReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
def reversedEdge (n i:ℕ):Prop:=i < 2^n ∧
  5*(vertex n i).2 < 12*(vertex n i).1 ∧ 7*(vertex n (i+1)).1 < 3*(vertex n (i+1)).2 ∧
  2^n*(vertex n i).1 < i*(vertex n i).2 ∧ (i+1)*(vertex n (i+1)).2 < 2^n*(vertex n (i+1)).1
theorem adjacent_change {P:ℕ→Prop} {i j:ℕ} (lt:i < j) (left:P i) (right:¬P j):
    ∃ k:ℕ,i≤k ∧ k < j ∧ P k ∧ ¬P (k+1):=by
  induction j,lt using Nat.le_induction with
  | base=>exact ⟨i,by omega,by omega,left,right⟩
  | succ j bound ih=>
    by_cases now:P j
    · exact ⟨j,by omega,by omega,now,right⟩
    · obtain ⟨k,l,h,a,b⟩:=ih now
      exact ⟨k,l,by omega,a,b⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- ArithmeticReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set MinkowskiLocalSlopes.Mesh
theorem nonzero_vertex {n i:ℕ} (fit:i≤2^n) (lo:0 < (vertex n i).1)
    (hi:2*(vertex n i).1 < (vertex n i).2):i*(vertex n i).2≠2^n*(vertex n i).1:=by
  induction n generalizing i with
  | zero=>
    norm_num at fit
    interval_cases i <;> norm_num [vertex] at *
  | succ n ih=>
    rcases Nat.mod_two_eq_zero_or_one i with h|h
    · obtain ⟨j,rfl⟩:∃j,i=2*j:=⟨i/2,by omega⟩
      rw [even_vertex] at lo hi ⊢
      rw [pow_succ] at fit ⊢
      intro eq
      apply ih (by omega : j≤2^n) lo hi
      nlinarith only [eq]
    · cases n with
      | zero=>
        norm_num at fit
        interval_cases i <;> norm_num [vertex,add] at *
      | succ n=>
        intro eq
        have cop:Nat.Coprime (2^(n+2)) i:=(Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h)).pow_left _
        have dvd:2^(n+2) ∣ i*(vertex (n+2) i).2:=eq ▸ dvd_mul_right _ _
        exact (not_le_of_gt (MinkowskiLocalSlopes.Mesh.Orbit.small_denom n i fit)) (Nat.le_of_dvd (positive (n+2) i) (cop.dvd_of_dvd_mul_left dvd))
theorem bounds_at (n k:ℕ):
    (5*(vertex n k).2 < 12*(vertex n k).1 ↔ 5/12 < point n k) ∧
    (7*(vertex n k).1 < 3*(vertex n k).2 ↔ point n k < 3/7):=by
  have dp:0 < ((vertex n k).2:ℝ):=by exact_mod_cast positive n k
  unfold point
  rw [div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) dp,div_lt_div_iff₀ dp (by norm_num : (0:ℝ) < 7)]
  norm_cast
  constructor <;> simp only [Nat.mul_comm]
theorem integer_row_adjacent:reversedRow ↔ ∃ n i:ℕ,reversedEdge n i:=by
  constructor
  · rintro ⟨n,i,j,ij,fit,lo,hi,up,dn⟩
    let P:=fun k=>2^n*(vertex n k).1 < k*(vertex n k).2
    obtain ⟨k,ik,kj,pos,neg⟩:=adjacent_change (P:=P) ij up (not_lt_of_ge dn.le)
    have a:=((bounds_at n i).1.mp lo).trans_le (point_order ik (by omega))
    have b:point n (k+1) < 3/7:=(point_order (by omega : k+1≤j) fit).trans_lt ((bounds_at n j).2.mp hi)
    have a':5/12 < point n (k+1):=a.trans_le (point_order (by omega) (by omega))
    have low:5*(vertex n (k+1)).2 < 12*(vertex n (k+1)).1:=(bounds_at ..).1.mpr a'
    have high:7*(vertex n (k+1)).1 < 3*(vertex n (k+1)).2:=(bounds_at ..).2.mpr b
    have nz:=nonzero_vertex (by omega : k+1≤2^n) (by omega) (by omega)
    exact ⟨n,k,by omega,(bounds_at ..).1.mpr a,high,pos,lt_of_le_of_ne (le_of_not_gt neg) nz⟩
  · rintro ⟨n,i,fit,rest⟩
    exact ⟨n,i,i+1,by omega,by omega,rest⟩
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CrossingCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset
theorem strict_point_order {n a b:ℕ} (lt:a<b) (fit:b≤2^n) : point n a < point n b := by
  have h:=width n a (by omega)
  have z:0<1/(((vertex n a).2:ℝ)*((vertex n (a+1)).2:ℝ)):=by
    exact one_div_pos.mpr (mul_pos (by exact_mod_cast positive n a) (by exact_mod_cast positive n (a+1)))
  exact (sub_pos.mp (h ▸ z)).trans_le (point_order (by omega) fit)
end MinkowskiSeparation.MixedGrowth.Chords
end

section
-- CountableFixedSecants
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiLocalSlopes.Mesh MixedGrowth.Chords Bisection OMA.S_oeis_a048820 Set
def lowerFixedSet (f:ℝ→ℝ):Set ℝ:={x∈Ioo (5/12:ℝ) (3/7) | f x=x}
theorem reverse_countable_stable {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f)
    (count:(lowerFixedSet f).Countable) (rev:reversedRow):
    ∃x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ (∃u:ℕ,x∉bracket u) ∧ ∃δ:ℝ,0<δ ∧
      ∀t∈Icc (0:ℝ) 1,|t-x|<δ → |f t-x| ≤ |t-x|:=by
  obtain ⟨n,i,w⟩:=integer_row_adjacent.mp rev
  obtain ⟨lo,hi,up,down⟩:=(vertex_comparison hf n i (i+1) w.1.le w.1).mp w.2
  let a:=point n i
  let b:=point n (i+1)
  have ab:a<b:=strict_point_order (Nat.lt_succ_self _) w.1
  have au:a∈Icc (0:ℝ) 1:=(mesh_value hf w.1.le).1
  have bu:b∈Icc (0:ℝ) 1:=(mesh_value hf w.1).1
  let clip:=Set.projIcc (0:ℝ) 1 (by norm_num)
  let g:=fun t:ℝ=>f (clip t)-t
  have cont:Continuous g:=(hf.1.restrict.comp continuous_projIcc).sub continuous_id
  have G (t:ℝ) (u:t∈Icc (0:ℝ) 1):g t=f t-t:=by simp [g,clip,Set.projIcc_of_mem _ u]
  have inside (t:ℝ) (u:t∈Icc a b):t∈Ioo (5/12:ℝ) (3/7):=⟨lo.trans_le u.1,u.2.trans_lt hi⟩
  have unit_ (t:ℝ) (u:t∈Icc a b):t∈Icc (0:ℝ) 1:=⟨au.1.trans u.1,u.2.trans bu.2⟩
  have small:(Icc a b ∩ g ⁻¹' {0}).Countable:=by
    apply count.mono
    intro t h
    refine ⟨inside t h.1,?_⟩
    have z:g t=0:=h.2
    rw [G t (unit_ t h.1)] at z
    exact sub_eq_zero.mp z
  obtain ⟨x,win,fix_,l,r,lx,xr,left,right⟩:=Crossing.countable_zeros_stable cont ab
    ((G a au).symm ▸ sub_pos.mpr up) ((G b bu).symm ▸ sub_neg.mpr down) small
  have X:=inside x ⟨win.1.le,win.2.le⟩
  have U:=unit_ x ⟨win.1.le,win.2.le⟩
  rw [G x U] at fix_
  have fx:f x=x:=sub_eq_zero.mp fix_
  let δ:=min (min (x-l) (r-x)) (min x (1-x))
  have pos:0<δ:=lt_min (lt_min (sub_pos.mpr lx) (sub_pos.mpr xr))
    (lt_min (by linarith [X.1]) (by linarith [X.2]))
  have e1:δ ≤ x-l:=(min_le_left ..).trans (min_le_left ..)
  have e2:δ ≤ r-x:=(min_le_left ..).trans (min_le_right ..)
  have e3:δ ≤ x:=(min_le_right ..).trans (min_le_left ..)
  have e4:δ ≤ 1-x:=(min_le_right ..).trans (min_le_right ..)
  have off:∃u:ℕ,x∉bracket u:=by
    by_contra! all_
    obtain ⟨y,_,yl,yx,_,_,Y,_⟩:=canonical_both_signs hf fx all_ pos
    have L:=left y ⟨by linarith only [yl,e1],yx⟩
    rw [G y ⟨by linarith only [yl,e3],yx.le.trans U.2⟩] at L
    linarith only [Y,L]
  refine ⟨x,X,fx,off,δ,pos,?_⟩
  intro t ut near_
  obtain ⟨L,R⟩:=abs_lt.mp near_
  rcases lt_trichotomy t x with H|H|H
  · have P:=left t ⟨by linarith only [L,e1],H⟩
    rw [G t ut] at P
    have M:=Orbit.increasing hf ut U H.le
    rw [fx] at M
    rw [abs_of_nonpos (sub_nonpos.mpr M),abs_of_nonpos (sub_nonpos.mpr H.le)]
    linarith only [P]
  · simp [H,fx]
  · have P:=right t ⟨H,by linarith only [R,e2]⟩
    rw [G t ut] at P
    have M:=Orbit.increasing hf U ut H.le
    rw [fx] at M
    rw [abs_of_nonneg (sub_nonneg.mpr M),abs_of_nonneg (sub_nonneg.mpr H.le)]
    linarith only [P]
end MinkowskiSeparation.CenterGrowth
end
namespace UnitRows
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ):V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
end UnitRows
open MinkowskiSeparation.CenterGrowth MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R2.H2 := by
  intro f hf cnt rev
  change ∃ n i j:ℕ,i < j ∧ j ≤ 2^n ∧ 5*(UnitRows.V n i).2 < 12*(UnitRows.V n i).1 ∧ 7*(UnitRows.V n j).1 < 3*(UnitRows.V n j).2 ∧ 2^n*(UnitRows.V n i).1 < i*(UnitRows.V n i).2 ∧ j*(UnitRows.V n j).2 < 2^n*(UnitRows.V n j).1 at rev
  simp only [UnitRows.eq_row] at rev
  obtain ⟨x,s,fx,_,cap⟩:=reverse_countable_stable hf cnt rev
  exact ⟨x,s,fx,cap⟩
