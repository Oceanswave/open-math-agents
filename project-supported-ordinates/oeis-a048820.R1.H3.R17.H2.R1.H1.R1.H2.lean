import OMAReductions.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1
/-! Projective support at rational ordinates is incompatible with periodic return of its positive slope. Credit: @Oceanswave. -/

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

-- DyadicOrbit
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
end MinkowskiLocalSlopes.Mesh.Orbit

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
def root : Box := ⟨0,1,1,1,0,1⟩
def Box.left (s : Box) : Box := ⟨s.a,s.b,s.a+s.c,s.b+s.d,2*s.j,2*s.m⟩
def Box.right (s : Box) : Box := ⟨s.a+s.c,s.b+s.d,s.c,s.d,2*s.j+1,2*s.m⟩
def mesh (n i : ℕ) : Box := ⟨(vertex n i).1,(vertex n i).2,(vertex n (i+1)).1,
  (vertex n (i+1)).2,i,2^n⟩
theorem mesh_zero : mesh 0 0=root := rfl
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

-- RationalJumpWord
namespace MinkowskiSeparation.Jump
def Reach (s:Box) := ∃ n i:ℕ,i<2^n ∧ s=mesh n i
end MinkowskiSeparation.Jump

-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh

-- FareyHeightSeparation
namespace MinkowskiSeparation.Bisection
open MinkowskiLocalSlopes.Mesh
def insideFarey (s:Box) (x:ℝ) := (s.a:ℝ) ≤ x*s.b ∧ x*s.d ≤ (s.c:ℝ)
end MinkowskiSeparation.Bisection

-- DyadicMixing
namespace MinkowskiSeparation.MixedGrowth
noncomputable def address (y:ℝ) (n:ℕ):ℕ:=⌊(2:ℝ)^n*y⌋₊
noncomputable def bit (y:ℝ) (n:ℕ):Bool:=decide (address y (n+1)≠2*address y n)
theorem cell_address {y:ℝ} (yp:0≤y) (n:ℕ):
    (address y n:ℝ)≤(2:ℝ)^n*y ∧ (2:ℝ)^n*y<(address y n:ℝ)+1:=
  ⟨Nat.floor_le (mul_nonneg (by positivity) yp),Nat.lt_floor_add_one _⟩
theorem address_succ {y:ℝ} (yp:0≤y) (n:ℕ):
    address y (n+1)=2*address y n+(if bit y n then 1 else 0):=by
  obtain ⟨l,r⟩:=cell_address yp n
  obtain ⟨a,b⟩:=cell_address yp (n+1)
  rw [pow_succ] at a b
  have lo:2*(address y n:ℝ)<(address y (n+1):ℝ)+1:=by linarith only [l,b]
  have hi:(address y (n+1):ℝ)<2*((address y n:ℝ)+1):=by linarith only [a,r]
  have x:2*address y n<address y (n+1)+1:=by exact_mod_cast lo
  have z:address y (n+1)<2*(address y n+1):=by exact_mod_cast hi
  unfold bit;split <;> simp only [decide_eq_true_eq,ne_eq,not_not] at * <;> omega
def Nondyadic (y:ℝ):Prop:=∀ n j:ℕ,y≠(j:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth

-- QuestionImageHeight
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection OMA.S_oeis_a048820 Set
theorem located_address {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (hx:x∈Icc (0:ℝ) 1)
    (yp:0≤f x) (nd:Nondyadic (f x)) (n:ℕ):
    address (f x) n<2^n ∧ insideFarey (mesh n (address (f x) n)) x:=by
  obtain ⟨i,sz,lo,hi,l,r⟩:=locate hf hx n
  have strict:(2:ℝ)^n*f x<(i:ℝ)+1:=by
    apply lt_of_le_of_ne r
    intro eq
    apply nd n (i+1)
    apply (eq_div_iff (by positivity : (2:ℝ)^n≠0)).mpr
    rw [mul_comm,Nat.cast_add,Nat.cast_one];exact eq
  have idx:address (f x) n=i:=(Nat.floor_eq_iff (mul_nonneg (by positivity) yp)).mpr ⟨l,strict⟩
  rw [idx]
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n i : (0:ℝ)<(vertex n i).2)).mp lo,
    (le_div_iff₀ (by exact_mod_cast positive n (i+1) : (0:ℝ)<(vertex n (i+1)).2)).mp hi⟩
end MinkowskiSeparation.MixedGrowth

-- RealFareyConjugacy
namespace MinkowskiSeparation.Chart
open OMA.S_oeis_a048820 Set
noncomputable def frac (s:Box) (u v:ℝ) := ((s.a:ℝ)*u+s.c*v)/((s.b:ℝ)*u+s.d*v)
def ChartLaw (s:Box) := ∀ f:ℝ→ℝ, IsMinkowskiQuestionMark f → ∀ u v:ℝ,0≤u → 0≤v → 0<u+v →
  (s.m:ℝ)*f (frac s u v)=s.j+f (v/(u+v))
theorem lower {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f (v/((u+v)+v))=f (v/(u+v)) := by
  let t:=v/(u+v)
  have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith)⟩
  have e : t/(1+t)=v/((u+v)+v):=by
    dsimp [t]; field_simp [hp.ne',show u+v+v≠0 by linarith]
  have a:=hf.2.2.2.2 t ht
  rw [e] at a;linarith
theorem upper {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {u v:ℝ} (hu:0≤u) (hv:0≤v)
    (hp:0<u+v) : 2*f ((u+v)/(u+(u+v)))=1+f (v/(u+v)) := by
  have qp:0<u+(u+v):=by linarith
  have a:=lower hf hv hu (by linarith : 0<v+u)
  have hz:u/(v+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have hw:u/((v+u)+u)∈Icc (0:ℝ) 1:=⟨div_nonneg hu (by linarith),(div_le_one (by linarith)).mpr (by linarith)⟩
  have e : 1-u/(v+u)=v/(u+v):=by field_simp [hp.ne',show v+u≠0 by linarith];ring
  have g : 1-u/((v+u)+u)=(u+v)/(u+(u+v)):=by field_simp [qp.ne',show v+u+u≠0 by linarith];ring
  have s:=hf.2.2.2.1 _ hz
  have r:=hf.2.2.2.1 _ hw
  rw [e] at s;rw [g] at r;linarith
theorem child_left {s:Box} (h:ChartLaw s) : ChartLaw s.left := by
  intro f hf u v hu hv hp
  have a:=h f hf (u+v) v hp.le hv (by linarith)
  have e:frac s.left u v=frac s (u+v) v:=by unfold frac;simp only [Box.left,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.left,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [a,lower hf hu hv hp]
theorem child_right {s:Box} (h:ChartLaw s) : ChartLaw s.right := by
  intro f hf u v hu hv hp
  have a:=h f hf u (u+v) hu hp.le (by linarith)
  have e:frac s.right u v=frac s u (u+v):=by unfold frac;simp only [Box.right,Nat.cast_add];congr 1 <;> ring
  rw [e]
  simp only [Box.right,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  linarith only [a,upper hf hu hv hp]
theorem mesh_conjugacy (n i:ℕ) (hi:i<2^n) : ChartLaw (mesh n i) := by
  induction n generalizing i with
  | zero=>
    have e:i=0:=by simpa using hi
    subst i;rw [mesh_zero]
    intro f hf u v _ _ _
    simp [root,frac]
  | succ n ih=>
    have small:i/2<2^n:=by rw [pow_succ] at hi;omega
    by_cases even:i%2=0
    · have e : i=2*(i/2):=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).left:=by nth_rw 1 [e];exact mesh_left ..
      rw [box_];exact child_left (ih _ small)
    · have e : i=2*(i/2)+1:=by omega
      have box_ : mesh (n+1) i=(mesh n (i/2)).right:=by nth_rw 1 [e];exact mesh_right ..
      rw [box_];exact child_right (ih _ small)
theorem reach_conjugacy {s:Box} (r:Jump.Reach s) : ChartLaw s := by
  obtain ⟨n,i,hi,rfl⟩:=r
  exact mesh_conjugacy n i hi
end MinkowskiSeparation.Chart

-- FourfoldWidths
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl
end MinkowskiSeparation.Bisection.Fourfold

-- MeshFanFlatness
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set
theorem fan_dens (n i t:ℕ):let J:=2^t*(i+1)
    den (n+t) (J-1)=den n i+t*den n (i+1) ∧
    den (n+t) J=den n (i+1) ∧ den (n+t) (J+1)=den n (i+2)+t*den n (i+1):=by
  induction t with
  | zero=>simp
  | succ t ih=>
    let J:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0<J:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have step:2^(t+1)*(i+1)=2*J:=by dsimp only [J];rw [pow_succ];ring
    dsimp only
    rw [step,←Nat.add_assoc,show 2*J-1=2*(J-1)+1 by omega,den_mid,den_even,den_mid,
      show J-1+1=J by omega]
    dsimp only [J] at *
    rw [l,c,r,Nat.succ_mul]
    omega
end MinkowskiSeparation.MixedGrowth

-- TangentDigitBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
def block (s:ℕ→Bool) (m:ℕ):ℕ→ℕ
  | 0=>0
  | t+1=>2*block s m t+if s (m+t) then 1 else 0
theorem block_address {x:ℝ} (xp:0≤x) (m n:ℕ):
    address x (m+n)=2^n*address x m+block (bit x) m n:=by
  induction n with
  | zero=>simp [block]
  | succ n ih=>rw [←Nat.add_assoc,address_succ xp,block,ih,pow_succ];ring
end MinkowskiSeparation.MixedGrowth.Chords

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

-- CrossingCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh Finset
theorem strict_point_order {n a b:ℕ} (lt:a<b) (fit:b≤2^n) : point n a < point n b := by
  have h:=width n a (by omega)
  have z:0<1/(((vertex n a).2:ℝ)*((vertex n (a+1)).2:ℝ)):=by
    exact one_div_pos.mpr (mul_pos (by exact_mod_cast positive n a) (by exact_mod_cast positive n (a+1)))
  exact (sub_pos.mp (h ▸ z)).trans_le (point_order (by omega) fit)
end MinkowskiSeparation.MixedGrowth.Chords

-- ProjectiveMeshChord
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh
noncomputable def projective (x : ℝ) : ℝ := x/(1-x)
noncomputable def levelValue (n i : ℕ) : ℝ := (i:ℝ)/2^n
end MinkowskiSeparation.MixedGrowth.Chords

-- QuestionGraphMeshLimits
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Filter Set
open scoped Topology
def bracketsGraph (f : ℝ → ℝ) (x : ℝ) (index : ℕ → ℕ) : Prop := ∀ n : ℕ,
    index n < 2^n ∧ point n (index n) ≤ x ∧ x ≤ point n (index n+1) ∧
    (index n:ℝ) ≤ (2:ℝ)^n*f x ∧ (2:ℝ)^n*f x ≤ (index n:ℝ)+1
theorem tendsto_from_below {w : ℕ → ℝ} {x : ℝ} (below : ∀ n,w n ≤ x)
    (error : ∀ n : ℕ,x-w n ≤ 1/((n:ℝ)+1)) : Tendsto w atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε ep
  obtain ⟨N,h⟩:=exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n late
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (below n)),neg_sub]
  apply (error n).trans_lt
  apply (div_lt_iff₀ (by positivity)).mpr
  have large:=(div_lt_iff₀ ep).mp h
  have ordered:(N:ℝ) ≤ n:=by exact_mod_cast late
  nlinarith only [large,mul_le_mul_of_nonneg_right ordered ep.le,ep]
theorem mesh_limits {f : ℝ → ℝ} {x : ℝ} {ix : ℕ → ℕ} (box : bracketsGraph f x ix) :
    Tendsto (fun n=>point n (ix n)) atTop (𝓝 x) ∧
    Tendsto (fun n=>levelValue n (ix n)) atTop (𝓝 (f x)) := by
  constructor
  · apply tendsto_from_below (fun n=>(box n).2.1)
    intro n
    have h:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n (ix n) (box n).1
    linarith only [h,(box n).2.2.1]
  · have below (n : ℕ) : levelValue n (ix n) ≤ f x :=
      (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using (box n).2.2.2.1)
    apply tendsto_from_below below
    intro n
    have p:0 < (2:ℝ)^n:=by positivity
    have h:(f x)-levelValue n (ix n) ≤ 1/2^n:=by
      unfold levelValue
      rw [sub_div' p.ne',div_le_div_iff_of_pos_right p]
      linarith only [(box n).2.2.2.2]
    apply h.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (Nat.lt_two_pow_self : n < 2^n)
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactTangentSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def ordinate (f:ℝ→ℝ) (z:ℝ):ℝ:=f (z/(1+z))
noncomputable def weight (s:Box) (z:ℝ):ℝ:=s.b+s.d*z
noncomputable def ray (s:Box) (z:ℝ):ℝ:=Chart.frac s 1 z
noncomputable def slope (s:Box) (z:ℝ):ℝ:=(s.m:ℝ)/(weight s z)^2
def Supports (F:ℝ→ℝ) (z L:ℝ):Prop:=∀ r:ℝ,0 ≤ r → F r-F z ≤ L*(r-z)
theorem ray_difference {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:weight s r≠0) (hz:weight s z≠0):
    ray s r-ray s z=(r-z)/(weight s r*weight s z):=by
  have unit:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  simp only [ray,Chart.frac,mul_one,weight] at *
  rw [div_sub_div _ _ hr hz]
  congr 1
  linear_combination (r-z)*unit
theorem ray_below_tangent {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:0 < weight s r) (hz:0 < weight s z):
    ray s r-ray s z ≤ (r-z)/(weight s z)^2:=by
  rw [ray_difference det hr.ne' hz.ne']
  apply (div_le_div_iff₀ (mul_pos hr hz) (sq_pos_of_pos hz)).mpr
  rw [pow_two,←mul_assoc,←mul_assoc]
  apply (mul_le_mul_iff_left₀ hz).mpr
  dsimp [weight]
  nlinarith only [mul_nonneg (Nat.cast_nonneg s.d) (sq_nonneg (r-z))]
end MinkowskiSeparation.MixedGrowth.Chords

-- ChordHullSupport
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Filter Set
open scoped Topology
theorem projective_strict {u v : ℝ} (ord : u < v) (v1 : v < 1) : projective u < projective v := by
  apply (div_lt_div_iff₀ (sub_pos.mpr (ord.trans v1)) (sub_pos.mpr v1)).mpr
  linarith only [ord]
noncomputable def rayUnit (v : ℝ) : ℝ := v/(1+v)
theorem rayUnit_mem {v : ℝ} (p : 0 ≤ v) : rayUnit v ∈ Ico (0:ℝ) 1 := by
  have d:0 < 1+v:=by linarith only [p]
  exact ⟨div_nonneg p d.le,(div_lt_one d).mpr (by linarith)⟩
theorem projective_rayUnit {v : ℝ} (p : 0 ≤ v) : projective (rayUnit v)=v := by
  have nz:1-rayUnit v≠0:=(sub_pos.mpr (rayUnit_mem p).2).ne'
  apply (div_eq_iff nz).mpr
  unfold rayUnit
  field_simp [show (1:ℝ)+v≠0 by linarith only [p]]
  <;> ring
end MinkowskiSeparation.MixedGrowth.Chords

-- SurvivingWordSupport
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem rayUnit_projective {x : ℝ} (low : 0 ≤ x) (hi : x < 1) : rayUnit (projective x)=x := by
  have nz:(1:ℝ)-x≠0:=(sub_pos.mpr hi).ne'
  have z0:0 ≤ projective x:=div_nonneg low (sub_pos.mpr hi).le
  apply (div_eq_iff (by linarith only [z0] : (1:ℝ)+projective x≠0)).mpr
  unfold projective
  field_simp
  <;> ring
theorem positive_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {z slope : ℝ} (zp : 0 < z) (hi : ordinate f z < 1) (line : Supports (ordinate f) z slope) : 0 < slope := by
  let x:=rayUnit z
  have dom:=rayUnit_mem zp.le
  let target:=(1+ordinate f z)/2
  have image:0 ≤ ordinate f z:=by
    have h:=Orbit.increasing hf (show (0:ℝ) ∈ Icc 0 1 by simp) (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) dom.1
    rw [hf.2.1] at h
    exact h
  have tgt:target∈Icc (f 0) (f 1):=by rw [hf.2.1,hf.2.2.1];dsimp[target];constructor <;> linarith only [image,hi]
  obtain ⟨u,du,eu⟩:=intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hf.1 tgt
  have upper:u < 1:=du.2.lt_of_ne (by intro eq;rw [eq,hf.2.2.1] at eu;dsimp[target] at eu;linarith only [eu,hi])
  have order:x < u:=by
    by_contra! le
    have h:=Orbit.increasing hf du (show x∈Icc (0:ℝ) 1 from ⟨dom.1,dom.2.le⟩) le
    rw [eu] at h
    change target ≤ ordinate f z at h
    dsimp[target] at h;linarith only [h,hi]
  have vp:0 ≤ projective u:=div_nonneg du.1 (sub_pos.mpr upper).le
  have left_:=projective_strict order upper
  change projective (rayUnit z) < projective u at left_
  rw [projective_rayUnit zp.le] at left_
  have bound:=line (projective u) vp
  change f (rayUnit (projective u))-ordinate f z ≤ slope*(projective u-z) at bound
  rw [rayUnit_projective du.1 upper,eu] at bound
  exact pos_of_mul_pos_left (by dsimp[target] at bound;linarith only [hi,bound] : 0 < slope*(projective u-z)) (sub_pos.mpr left_).le
end MinkowskiSeparation.MixedGrowth.Chords.Rotation

-- FixedContactParameters
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology
noncomputable def param (s:Box) (x:ℝ):ℝ:=(s.b*x-s.a)/(s.c-s.d*x)
theorem param_at_point {s:Box} {x:ℝ} (bp:0 < s.b) (dp:0 < s.d)
    (l:(s.a:ℝ)/s.b < x) (r:x < (s.c:ℝ)/s.d):
    0 < param s x ∧ ray s (param s x)=x:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have L:0 < s.b*x-s.a:=by linarith only [(div_lt_iff₀ b).mp l]
  have R:0 < s.c-s.d*x:=by linarith only [(lt_div_iff₀ d).mp r]
  have pos:0 < param s x:=div_pos L R
  refine ⟨pos,?_⟩
  have e:(s.c-s.d*x)*param s x=s.b*x-s.a:=by
    rw [mul_comm,param,div_mul_cancel₀ _ R.ne']
  change (s.a*1+s.c*param s x)/(s.b*1+s.d*param s x)=x
  apply (div_eq_iff (by positivity : (s.b:ℝ)*1+s.d*param s x≠0)).mpr
  linarith only [e]
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactSecantOrder
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
open scoped Topology
def SecantSupport (F:ℝ→ℝ) (s:Box) (z:ℝ):Prop:=∀ r:ℝ,0 ≤ r →
    F r-F z ≤ ((s.m:ℝ)/(weight s r*weight s z))*(r-z)
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactTailScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def suffixValue (x:ℝ) (n:ℕ):ℝ:=(2:ℝ)^n*x-address x n
end MinkowskiSeparation.MixedGrowth.Chords

-- GraphSupportUniqueness
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh
open scoped Topology
theorem graph_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (dom:x∈Icc (0:ℝ) 1) (unit:f x∈Ico (0:ℝ) 1) (nd:Nondyadic (f x)) (n:ℕ):
    let i:=address (f x) n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf dom unit.1 nd n
  let i:=address (f x) n
  have avoid (k:ℕ) (bound:k≤2^n):point n k≠x:=by
    intro eq
    have val:=(mesh_value hf bound).2
    rw [eq] at val
    exact nd n k val
  have L:point n i≤x:=(div_le_iff₀ (by exact_mod_cast positive n i : 0 < ((vertex n i).2:ℝ))).mpr loc.1
  have R:x≤point n (i+1):=(le_div_iff₀ (by exact_mod_cast positive n (i+1) : 0 < ((vertex n (i+1)).2:ℝ))).mpr loc.2
  exact ⟨sz,L.lt_of_ne (avoid _ sz.le),R.lt_of_ne (avoid _ (by omega)).symm⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- ProjectiveTailCharts
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
def oddsBox (s : Box) : Box := ⟨s.a,s.b-s.a,s.c,s.d-s.c,s.j,s.m⟩
theorem proper_mesh (n i : ℕ) (fit : i < 2^n) :
    (mesh n i).a < (mesh n i).b ∧ (mesh n i).c ≤ (mesh n i).d := by
  induction n generalizing i with
  | zero=>have eq:i=0:=by simpa using fit
          subst i;decide
  | succ n ih=>
    have h:i/2 < 2^n:=by rw [pow_succ] at fit;omega
    have p:=ih _ h
    rcases Nat.mod_two_eq_zero_or_one i with even|odd
    · have eq:i=2*(i/2):=by omega
      conv => lhs;lhs;rw [eq,mesh_left]
      rw [show mesh (n+1) i=(mesh n (i/2)).left by nth_rw 1 [eq];exact mesh_left ..]
      change _ ∧ (mesh n (i/2)).a+(mesh n (i/2)).c ≤ (mesh n (i/2)).b+(mesh n (i/2)).d
      exact ⟨p.1,by omega⟩
    · rw [show mesh (n+1) i=(mesh n (i/2)).right by nth_rw 1 [show i=2*(i/2)+1 by omega];exact mesh_right ..]
      exact ⟨Nat.add_lt_add_of_lt_of_le p.1 p.2,p.2⟩
theorem odds_det {s : Box} (proper : s.a < s.b ∧ s.c ≤ s.d) (unit : s.b*s.c=s.a*s.d+1) :
    (oddsBox s).b*(oddsBox s).c=(oddsBox s).a*(oddsBox s).d+1 := by
  change (s.b-s.a)*s.c=s.a*(s.d-s.c)+1
  have l:=Nat.sub_add_cancel proper.1.le
  have r:=Nat.sub_add_cancel proper.2
  nlinarith only [unit,congrArg (fun k:ℕ=>k*s.c) l,congrArg (fun k:ℕ=>s.a*k) r]
theorem odds_ray {s : Box} (proper : s.a < s.b ∧ s.c ≤ s.d) {u : ℝ} (up : 0 ≤ u) :
    ray s u ∈ Ico (0:ℝ) 1 ∧ ray (oddsBox s) u=projective (ray s u) := by
  let A:ℝ:=s.a+s.c*u
  let B:ℝ:=s.b+s.d*u
  have a:0 ≤ A:=by dsimp[A];positivity
  have gt:(s.a:ℝ) < s.b:=by exact_mod_cast proper.1
  have ge:(s.c:ℝ) ≤ s.d:=by exact_mod_cast proper.2
  have ab:A < B:=add_lt_add_of_lt_of_le gt (mul_le_mul_of_nonneg_right ge up)
  have bp:=a.trans_lt ab
  have repr:ray s u=A/B:=by simp [ray,Chart.frac,A,B]
  have v:A/B < 1:=(div_lt_one bp).mpr ab
  refine ⟨⟨repr ▸ div_nonneg a bp.le,repr ▸ v⟩,?_⟩
  have repr':ray (oddsBox s) u=A/(B-A):=by
    simp only [ray,Chart.frac,oddsBox,mul_one,Nat.cast_sub proper.1.le,Nat.cast_sub proper.2,A,B]
    congr 1 <;> ring
  rw [repr',repr,projective]
  apply (div_eq_div_iff (sub_pos.mpr ab).ne' (sub_pos.mpr v).ne').mpr
  field_simp [bp.ne']
  <;> ring
theorem supported_tail_secants {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {x z : ℝ}
    {s : Box} {scale_ : ℝ} (reach : Jump.Reach s) (proper : s.a < s.b ∧ s.c ≤ s.d)
    (unit : s.b*s.c=s.a*s.d+1) (zp : 0 < z) (atX : ray s z=x)
    (positive : 0 < scale_) (upper : Supports (ordinate f) (projective x) scale_) :
    SecantSupport (fun v=>ordinate f v/scale_) (oddsBox s) z := by
  intro r rp
  have chart (v : ℝ) (vp : 0 ≤ v) :
      (s.m:ℝ)*ordinate f (ray (oddsBox s) v)=s.j+ordinate f v := by
    obtain ⟨inside,eq⟩:=odds_ray proper vp
    have val:=Chart.reach_conjugacy reach f hf 1 v (by norm_num) vp (by linarith)
    change (s.m:ℝ)*f (rayUnit (ray (oddsBox s) v))=s.j+ordinate f v
    rw [eq,Rotation.rayUnit_projective inside.1 inside.2]
    exact val
  have old:=odds_ray proper zp.le
  have now:=odds_ray proper rp
  have zroot:ray (oddsBox s) z=projective x:=old.2.trans (congrArg projective atX)
  have rr:0 ≤ ray (oddsBox s) r:=now.2 ▸ div_nonneg now.1.1 (sub_pos.mpr now.1.2).le
  have ch:=upper (ray (oddsBox s) r) rr
  rw [←zroot] at ch
  have bw:0 < ((oddsBox s).b:ℝ):=by exact_mod_cast Nat.sub_pos_of_lt proper.1
  have wr:0 < weight (oddsBox s) r:=by unfold weight;positivity
  have wz:0 < weight (oddsBox s) z:=by unfold weight;positivity
  rw [ray_difference (odds_det proper unit) wr.ne' wz.ne'] at ch
  have gain:=mul_le_mul_of_nonneg_left ch (Nat.cast_nonneg (α:=ℝ) s.m)
  have dx:ordinate f r-ordinate f z ≤ (s.m:ℝ)*(scale_*((r-z)/(weight (oddsBox s) r*weight (oddsBox s) z))):=by
    linarith only [gain,chart r rp,chart z zp.le]
  rw [←sub_div]
  apply (div_le_iff₀ positive).mpr
  change _ ≤ ((s.m:ℝ)/(weight (oddsBox s) r*weight (oddsBox s) z)*(r-z))*scale_
  convert dx using 1 <;> ring
end MinkowskiSeparation.MixedGrowth.Chords

-- UpperSupportTails
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem support_from_secant {F : ℝ → ℝ} {s : Box} {u : ℝ} (up : 0 ≤ u) (bp : 0 < s.b)
    (det : s.b*s.c=s.a*s.d+1) (sec : SecantSupport F s u) : Supports F u (slope s u) := by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wu:0 < weight s u:=by unfold weight;positivity
  have cr:=ray_below_tangent det wr wu
  rw [ray_difference det wr.ne' wu.ne'] at cr
  have g:=mul_le_mul_of_nonneg_left cr (Nat.cast_nonneg (α:=ℝ) s.m)
  apply (sec r rp).trans
  unfold slope
  convert g using 1 <;> ring
theorem suffix_shift {y : ℝ} (yp : 0 ≤ y) (m n : ℕ) :
    address (suffixValue y m) n=block (bit y) m n := by
  have s0:0 ≤ suffixValue y m:=sub_nonneg.mpr (cell_address yp m).1
  apply (Nat.floor_eq_iff (mul_nonneg (by positivity) s0)).mpr
  obtain ⟨l,r⟩:=cell_address yp (m+n)
  rw [block_address yp,pow_add] at l r
  push_cast at l r
  unfold suffixValue
  constructor <;> linarith only [l,r]
theorem suffix_nondyadic {y : ℝ} (nd : Nondyadic y) (m : ℕ) : Nondyadic (suffixValue y m) := by
  intro n j eq
  apply nd (m+n) (2^n*address y m+j)
  unfold suffixValue at eq
  have h:=(eq_div_iff (by positivity : (2:ℝ)^n≠0)).mp eq
  apply (eq_div_iff (by positivity : (2:ℝ)^(m+n)≠0)).mpr
  rw [pow_add];push_cast
  linarith only [h]
theorem supported_ordinate_bounds {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z : ℝ} (zp : 0 ≤ z)
    (nd : Nondyadic (ordinate f z)) : ordinate f z ∈ Ico (0:ℝ) 1 := by
  have dom:=rayUnit_mem zp
  let x:=rayUnit z
  have xu:x∈Icc (0:ℝ) 1:=⟨dom.1,dom.2.le⟩
  have l:=Orbit.increasing hf (show (0:ℝ)∈Icc 0 1 by simp) xu dom.1
  have r:=Orbit.increasing hf xu (show (1:ℝ)∈Icc 0 1 by simp) dom.2.le
  rw [hf.2.1] at l
  rw [hf.2.2.1] at r
  refine ⟨l,r.lt_of_ne ?_⟩
  have h:=nd 0 1
  norm_num at h
  exact h
theorem upper_support_suffix_exact {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) (m : ℕ) :
    let cell:=oddsBox (mesh m (address (ordinate f z) m))
    ∃ u : ℝ,0 < u ∧ ray cell u=z ∧ 0 < slope cell u ∧ Supports (ordinate f) u (slope cell u*P) ∧
      ordinate f u=suffixValue (ordinate f z) m := by
  let y:=ordinate f z
  let x:=rayUnit z
  let i:=address y m
  let s:=mesh m i
  let u:=param s x
  have dom:=rayUnit_mem zp.le
  have unit:=supported_ordinate_bounds hf zp.le nd
  obtain ⟨fit,l,r⟩:=graph_interior hf ⟨dom.1,dom.2.le⟩ unit nd m
  have b:0 < s.b:=positive m i
  have d:0 < s.d:=positive m (i+1)
  obtain ⟨up,atX⟩:=param_at_point (s:=s) b d l r
  change 0 < u at up
  have proper:=proper_mesh m i fit
  have det:=oriented m i fit
  have reach:Jump.Reach s:=⟨m,i,fit,rfl⟩
  have root:Supports (ordinate f) (projective x) P:=by
    dsimp only [x];rwa [projective_rayUnit zp.le]
  have sec:=supported_tail_secants hf reach proper det up atX pp root
  have bp:0 < (oddsBox s).b:=Nat.sub_pos_of_lt proper.1
  have tangent:=support_from_secant up.le bp (odds_det proper det) sec
  let p:=slope (oddsBox s) u
  have ppos:0 < p:=by
    have mp:(0:ℝ) < (oddsBox s).m:=by change 0 < ((2^m:ℕ):ℝ);positivity
    dsimp only [p,slope,weight]
    positivity
  have atRoot:ray (oddsBox s) u=z:=((odds_ray proper up.le).2.trans (congrArg projective atX)).trans (projective_rayUnit zp.le)
  refine ⟨u,up,atRoot,ppos,?_,?_⟩
  · intro v vp
    have h:=tangent v vp
    change ordinate f v/P-ordinate f u/P ≤ p*(v-u) at h
    rw [←sub_div] at h
    linarith only [(div_le_iff₀ pp).mp h]
  · have value:(s.m:ℝ)*f (ray s u)=s.j+ordinate f u:=
      Chart.mesh_conjugacy m i fit f hf 1 u (by norm_num) up.le (by linarith only [up])
    rw [atX] at value
    change ((2^m:ℕ):ℝ)*y=(address y m:ℝ)+ordinate f u at value
    push_cast at value
    change ordinate f u=(2:ℝ)^m*y-address y m
    linarith only [value]
theorem upper_support_suffix {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) (m : ℕ) :
    ∃ u L : ℝ,0 < u ∧ 0 < L ∧ Supports (ordinate f) u L ∧ ordinate f u=suffixValue (ordinate f z) m := by
  obtain ⟨u,up,_,lp,line_,eq⟩:=upper_support_suffix_exact hf zp pp line nd m
  exact ⟨u,_,up,mul_pos lp pp,line_,eq⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- PeriodicProjectiveScale
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem fixed_chart_trace {s : Box} {z : ℝ} (zp : 0 ≤ z) (bp : 0 < s.b)
    (unit : s.b*s.c=s.a*s.d+1) (fix : ray s z=z) :
    (weight s z)^2+1=((s.b:ℝ)+s.c)*weight s z := by
  have wp:0 < weight s z:=by unfold weight;positivity
  change ((s.a:ℝ)*1+s.c*z)/((s.b:ℝ)*1+s.d*z)=z at fix
  simp only [mul_one] at fix
  have h:=(div_eq_iff (show (s.b:ℝ)+s.d*z≠0 from wp.ne')).mp fix
  have det:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast unit
  unfold weight
  linear_combination -(s.d:ℝ)*h-det
theorem no_integral_trace_at_scale (M A : ℕ) (big : 1 < M) {w : ℝ}
    (tr : w^2+1=(A:ℝ)*w) (eq : w^2=M) : False := by
  have sq:=congrArg (fun v:ℝ=>v^2) tr
  rw [eq,mul_pow,eq] at sq
  have natEq:(M+1)^2=A^2*M:=by exact_mod_cast sq
  have dv:M ∣ (M+1)^2:=natEq ▸ dvd_mul_left _ _
  have cop:M.Coprime ((M+1)^2):=(Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)).pow_right 2
  have one:=Nat.eq_one_of_dvd_coprimes cop (dvd_refl M) dv
  omega
theorem bounded_scale_fixed {G : ℝ → Prop} {P k c u : ℝ} (pos : 0 < P) (kp : 0 < k)
    (cp : 0 < c) (initial : G P) (bounds : ∀ p,G p → c ≤ p ∧ p ≤ u)
    (step : ∀ p,0 < p → G p → G (k*p)) : k=1 := by
  have orbit (n : ℕ) : G (k^n*P) := by
    induction n with
    | zero=>simpa using initial
    | succ n ih=>rw [pow_succ];convert step _ (by positivity) ih using 1 <;> ring
  rcases lt_trichotomy k 1 with less|eq|more
  · obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (P/c) ((one_lt_inv₀ kp).mpr less)
    rw [inv_pow] at h
    have hp:0 < k^n:=by positivity
    have b:=(bounds _ (orbit n)).1
    have v:(P/c)*k^n < 1:=by simpa only [one_div] using (lt_div_iff₀ hp).mp (show P/c < 1/k^n by simpa only [one_div] using h)
    exfalso
    have e:(P/c)*k^n=(P*k^n)/c:=by ring
    rw [e,div_lt_one cp] at v
    linarith only [v,b]
  · exact eq
  · obtain ⟨n,h⟩:=pow_unbounded_of_one_lt (u/P) more
    have v:=(div_lt_iff₀ pos).mp h
    exact False.elim (not_lt_of_ge (bounds _ (orbit n)).2 v)
end MinkowskiSeparation.MixedGrowth.Chords

-- SupportedPeriodicExclusion
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Filter
open scoped Topology
theorem support_bounds_at {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ} (zp : 0 < z)
    (pp : 0 < P) (initial : Supports (ordinate f) z P) (hi : ordinate f z < 1) :
    ∃ c u : ℝ,0 < c ∧ ∀ p,Supports (ordinate f) z p → c ≤ p ∧ p ≤ u := by
  have right : ∃ r : ℝ,0 ≤ r ∧ ordinate f z < ordinate f r := by
    by_contra! none
    have zero : Supports (ordinate f) z 0:=by intro r rp;rw [zero_mul];linarith only [none r rp]
    exact (lt_irrefl 0) (Rotation.positive_support hf zp hi zero)
  obtain ⟨r,rp,gain⟩:=right
  have move : 0 < r-z:=pos_of_mul_pos_right (lt_of_lt_of_le (sub_pos.mpr gain) (initial r rp)) pp.le
  refine ⟨(ordinate f r-ordinate f z)/(r-z),(ordinate f z-ordinate f 0)/z,div_pos (sub_pos.mpr gain) move,?_⟩
  intro p line
  exact ⟨(div_le_iff₀ move).mpr (line r rp),(le_div_iff₀ zp).mpr (by linarith only [line 0 le_rfl])⟩
theorem same_ordinate_param {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {u v : ℝ}
    (up : 0 ≤ u) (vp : 0 ≤ v) (eq : ordinate f u=ordinate f v) (nd : Nondyadic (ordinate f v)) : u=v := by
  have conv (r : ℝ) (rp : 0 ≤ r) (nd_ : Nondyadic (ordinate f r)) :
      Tendsto (fun n=>point n (address (ordinate f r) n)) atTop (𝓝 (rayUnit r)) := by
    have dom:=rayUnit_mem rp
    have unit:=supported_ordinate_bounds hf rp nd_
    apply (mesh_limits (f:=f) (ix:=fun n=>address (ordinate f r) n) ?_).1
    intro n
    obtain ⟨fit,l,h⟩:=graph_interior hf ⟨dom.1,dom.2.le⟩ unit nd_ n
    obtain ⟨a,b⟩:=cell_address unit.1 n
    exact ⟨fit,l.le,h.le,a,b.le⟩
  have a:=conv u up (eq ▸ nd)
  rw [eq] at a
  have h:=tendsto_nhds_unique a (conv v vp nd)
  simpa only [projective_rayUnit up,projective_rayUnit vp] using congrArg projective h
theorem no_pure_periodic_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z))
    {m : ℕ} (mp : 0 < m) (repeat_ : suffixValue (ordinate f z) m=ordinate f z) : False := by
  let y:=ordinate f z
  let s:=mesh m (address y m)
  let cell:=oddsBox s
  have un:=supported_ordinate_bounds hf zp.le nd
  have dom:=rayUnit_mem zp.le
  have fit:address y m < 2^m:=(graph_interior hf ⟨dom.1,dom.2.le⟩ un nd m).1
  have proper:=proper_mesh m (address y m) fit
  have bp:0 < cell.b:=Nat.sub_pos_of_lt proper.1
  have det:cell.b*cell.c=cell.a*cell.d+1:=odds_det proper (oriented m _ fit)
  have inherit (p : ℝ) (pos : 0 < p) (yes : Supports (ordinate f) z p) :
      ray cell z=z ∧ 0 < slope cell z ∧ Supports (ordinate f) z (slope cell z*p) := by
    obtain ⟨u,up,atRoot,kp,next,value⟩:=upper_support_suffix_exact hf zp pos yes nd m
    have eq:=same_ordinate_param hf up.le zp.le (value.trans repeat_) nd
    subst u
    exact ⟨atRoot,kp,next⟩
  obtain ⟨c,U,cp,bounds⟩:=support_bounds_at hf zp pp line un.2
  obtain ⟨fixed,kp,_⟩:=inherit P pp line
  have k:=bounded_scale_fixed pp kp cp line bounds (fun p pos yes=>(inherit p pos yes).2.2)
  have trace_:=(fixed_chart_trace zp.le bp det fixed)
  have wp:0 < weight cell z:=by unfold weight;positivity
  have eq:(weight cell z)^2=(cell.m:ℝ):=by
    change (cell.m:ℝ)/(weight cell z)^2=1 at k
    simpa only [one_mul] using ((div_eq_iff (sq_pos_of_pos wp).ne').mp k).symm
  have big:1 < cell.m:=show 1 < 2^m from one_lt_pow₀ (by decide) mp.ne'
  apply no_integral_trace_at_scale cell.m (cell.b+cell.c) big (w:=weight cell z) _ eq
  simpa only [Nat.cast_add] using trace_
end MinkowskiSeparation.MixedGrowth.Chords

-- SupportedRationalCycles
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set
theorem suffix_compose {y : ℝ} (yp : 0 ≤ y) (m t : ℕ) :
    suffixValue (suffixValue y m) t=suffixValue y (m+t) := by
  unfold suffixValue
  change (2:ℝ)^t*((2:ℝ)^m*y-address y m)-address (suffixValue y m) t=_
  rw [suffix_shift yp,block_address yp,pow_add]
  push_cast
  ring
theorem rational_suffix_collision (r : ℚ) (rp : 0 ≤ (r:ℝ)) :
    ∃ m t : ℕ,0 < t ∧ suffixValue (r:ℝ) (m+t)=suffixValue (r:ℝ) m := by
  let q:=r.den
  let num (n : ℕ) : ℤ:=(2:ℤ)^n*r.num-(q:ℤ)*address (r:ℝ) n
  have qr:0 < (q:ℝ):=by exact_mod_cast r.pos
  have prod (n : ℕ) : (q:ℝ)*suffixValue (r:ℝ) n=(num n:ℝ) := by
    have e:(q:ℝ)*(r:ℝ)=r.num:=by rw [Rat.cast_def];change (q:ℝ)*(_/q)=_;field_simp
    dsimp [num,suffixValue]
    push_cast
    linear_combination (2:ℝ)^n*e
  have lim (n : ℕ) : 0 ≤ num n ∧ num n < q := by
    obtain ⟨lo,hi⟩:=cell_address rp n
    have a:0 ≤ suffixValue (r:ℝ) n:=sub_nonneg.mpr lo
    have b:suffixValue (r:ℝ) n < 1:=by unfold suffixValue;linarith only [hi]
    have l:=mul_nonneg qr.le a
    have h:=mul_lt_mul_of_pos_left b qr
    rw [prod] at l
    rw [prod,mul_one] at h
    exact ⟨by exact_mod_cast l,by exact_mod_cast h⟩
  let index (n : ℕ) : Fin q:=⟨(num n).toNat,by have h:=lim n;omega⟩
  obtain ⟨i,j,diff,same⟩:=Finite.exists_ne_map_eq_of_infinite index
  have ij:=congrArg Fin.val same
  change (num i).toNat=(num j).toNat at ij
  have nEq:num i=num j:=by have h:=lim i;have k:=lim j;omega
  have val:suffixValue (r:ℝ) i=suffixValue (r:ℝ) j:=
    (mul_right_inj' qr.ne').mp ((prod i).trans ((congrArg (fun n:ℤ=>(n:ℝ)) nEq).trans (prod j).symm))
  rcases lt_or_gt_of_ne diff with l|g
  · exact ⟨i,j-i,by omega,by rwa [show i+(j-i)=j by omega,eq_comm]⟩
  · exact ⟨j,i-j,by omega,by rwa [show j+(i-j)=i by omega]⟩
theorem irrational_nondyadic_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) (nd : Nondyadic (ordinate f z)) :
    Irrational (ordinate f z) := by
  rintro ⟨r,e⟩
  have y0:0 ≤ ordinate f z:=(supported_ordinate_bounds hf zp.le nd).1
  obtain ⟨m,t,tp,eq⟩:=rational_suffix_collision r (e ▸ y0)
  rw [e] at eq
  obtain ⟨u,L,up,lp,next,ev⟩:=upper_support_suffix hf zp pp line nd m
  have cyc : suffixValue (ordinate f u) t=ordinate f u:=by rw [ev,suffix_compose y0,eq]
  exact no_pure_periodic_support hf up lp next (ev ▸ suffix_nondyadic nd m) tp cyc
end MinkowskiSeparation.MixedGrowth.Chords

-- ExcursionRationalContacts
namespace MinkowskiSeparation.Bisection.Excursion
open Set OMA.S_oeis_a048820
theorem sq_le_pow (k:ℕ) (h:4 ≤ k): k^2 ≤ 2^k:=by
  induction k,h using Nat.le_induction with
  | base=>decide
  | succ k hk ih=>
    rw [pow_succ (2:ℕ) k];have a:2*k+1 ≤ k^2:=by nlinarith only [Nat.mul_le_mul hk (show 1 ≤ k by omega),Nat.mul_le_mul_left k hk,hk]
    nlinarith only [ih,a]
end MinkowskiSeparation.Bisection.Excursion

-- VertexLeftSecant
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Bisection.Fourfold Set
theorem vertex_left_secant {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ}
    (fit : i+1 ≤ 2^n) {P δ : ℝ} (pp : 0 < P) (dp : 0 < δ) :
    ∃ u : ℝ,0 ≤ u ∧ u < point n (i+1) ∧ point n (i+1)-u < δ ∧
      f (point n (i+1))-f u < P*(point n (i+1)-u) := by
  let b:ℝ:=den n i
  let q:ℝ:=den n (i+1)
  have bp:0 < b:=by change 0 < ((vertex n i).2:ℝ);exact_mod_cast positive n i
  have qp:0 < q:=by change 0 < ((vertex n (i+1)).2:ℝ);exact_mod_cast positive n (i+1)
  obtain ⟨k,hk⟩:=exists_nat_gt (max ((q*b+q^2)/P) (1/δ))
  let t:=k+4
  have t4:4 ≤ t:=by omega
  have tk:(k:ℝ) ≤ t:=by exact_mod_cast (by omega : k ≤ t)
  have t1:(1:ℝ) ≤ t:=by exact_mod_cast (by omega : 1 ≤ t)
  have far:(q*b+q^2)/P < (t:ℝ):=((le_max_left _ _).trans_lt hk).trans_le tk
  have large:1/δ < (t:ℝ):=((le_max_right _ _).trans_lt hk).trans_le tk
  let J:=2^t*(i+1)
  let m:=n+t
  have jp:0 < J:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have bound:J ≤ 2^m:=by change 2^t*(i+1) ≤ 2^(n+t);rw [pow_add 2 n t,mul_comm (2^n)];exact Nat.mul_le_mul_left _ fit
  have last:J-1+1=J:=by omega
  have left:J-1 < 2^m:=by omega
  have mid:point m J=point n (i+1):=MinkowskiLocalSlopes.Mesh.Orbit.inherited .. 
  have dy:f (point m J)-f (point m (J-1))=1/(2:ℝ)^m:=by
    rw [(mesh_value hf bound).2,(mesh_value hf left.le).2, ←sub_div]
    have e:(J:ℝ)-((J-1:ℕ):ℝ)=1:=by rw [Nat.cast_sub (by omega : 1 ≤ J)];push_cast;ring
    rw [e]
  have lens:=fan_dens n i t
  have leftden:den m (J-1)=den n i+t*den n (i+1):=lens.1
  have center:den m J=den n (i+1):=lens.2.1
  have w:=width m (J-1) left
  rw [last] at w
  change point m J-point m (J-1)=1/((den m (J-1):ℝ)*den m J) at w
  rw [leftden,center] at w
  push_cast at w
  change point m J-point m (J-1)=1/((b+(t:ℝ)*q)*q) at w
  have gain:(b+(t:ℝ)*q)*q < P*(2:ℝ)^m:=by
    have sq:(t:ℝ)^2 ≤ (2:ℝ)^t:=by exact_mod_cast MinkowskiSeparation.Bisection.Excursion.sq_le_pow t t4
    have growth:(2:ℝ)^t ≤ (2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) (by dsimp[m];omega)
    have hi:=mul_lt_mul_of_pos_right ((div_lt_iff₀ pp).mp far) (zero_lt_one.trans_le t1)
    have lo:=mul_le_mul_of_nonneg_right t1 (mul_nonneg qp.le bp.le)
    have cap:=mul_le_mul_of_nonneg_left (sq.trans growth) pp.le
    nlinarith only [hi,lo,cap]
  refine ⟨point m (J-1),by unfold point;positivity,?_,?_,?_⟩
  · rw [←mid]
    exact strict_point_order (by omega : J-1 < J) bound
  · rw [←mid]
    have h:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m (J-1) left
    rw [last] at h
    apply h.trans_lt
    apply (div_lt_iff₀ (by positivity)).mpr
    have cmp:(t:ℝ) ≤ m:=by exact_mod_cast (by dsimp[m];omega : t ≤ m)
    nlinarith only [(div_lt_iff₀ dp).mp large,mul_le_mul_of_nonneg_right cmp dp.le,dp]
  · rw [←mid,dy,w,mul_one_div]
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [gain])
end MinkowskiSeparation.MixedGrowth.Chords

-- AllSupportOrdinates
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set
theorem projective_expands {u x : ℝ} (u0 : 0 ≤ u) (ux : u ≤ x) (x1 : x < 1) :
    x-u ≤ projective x-projective u := by
  have xu:0 < 1-x:=sub_pos.mpr x1
  have uu:0 < 1-u:=sub_pos.mpr (ux.trans_lt x1)
  have eq:projective x-projective u=(x-u)/((1-x)*(1-u)):=by unfold projective;field_simp;ring
  have small:(1-x)*(1-u) ≤ 1:=by
    apply (mul_le_mul_of_nonneg_right (by linarith only [u0,ux] : 1-x ≤ 1) uu.le).trans
    linarith only [u0]
  rw [eq]
  apply (le_div_iff₀ (mul_pos xu uu)).mpr
  simpa only [mul_one] using mul_le_mul_of_nonneg_left small (sub_nonneg.mpr ux)
theorem nondyadic_at_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) : Nondyadic (ordinate f z) := by
  intro n j value
  let x:=rayUnit z
  have dom:=rayUnit_mem zp.le
  have unit:x∈Icc (0:ℝ) 1:=⟨dom.1,dom.2.le⟩
  have exact_ : x=point n j:=Orbit.dyadic_fiber hf unit n j value
  have yu:=Orbit.increasing hf unit (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) unit.2
  rw [hf.2.2.1] at yu
  change ordinate f z ≤ 1 at yu
  rw [value] at yu
  have bound:j ≤ 2^n:=by exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^n)).mp yu
  have pos:0 < j:=by
    by_contra! zero
    have j0:j=0:=by omega
    rw [j0] at value
    have xzero : f x=0:=by change f (z/(1+z))=0;simpa [ordinate] using value
    have back:=Orbit.dyadic_fiber hf unit 0 0 (by simpa using xzero)
    have x0:0 < x:=div_pos zp (by linarith only [zp])
    norm_num [point,vertex] at back
    linarith only [x0,back]
  let i:=j-1
  have id:i+1=j:=by dsimp[i];omega
  obtain ⟨u,u0,ux,_,gain⟩:=vertex_left_secant hf (n:=n) (i:=i) (id ▸ bound) pp (by norm_num : (0:ℝ) < 1)
  rw [id,←exact_] at ux gain
  have u1:u < 1:=ux.trans dom.2
  have r0:0 ≤ projective u:=div_nonneg u0 (sub_pos.mpr u1).le
  have upper:=line (projective u) r0
  change f (rayUnit (projective u))-f x ≤ P*(projective u-z) at upper
  rw [Rotation.rayUnit_projective u0 u1] at upper
  have exp:=projective_expands u0 ux.le dom.2
  have back:projective x=z:=projective_rayUnit zp.le
  rw [back] at exp
  linarith only [gain,upper,mul_le_mul_of_nonneg_left exp pp.le]
theorem irrational_at_support {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {z P : ℝ}
    (zp : 0 < z) (pp : 0 < P) (line : Supports (ordinate f) z P) : Irrational (ordinate f z) :=
  irrational_nondyadic_support hf zp pp line (nondyadic_at_support hf zp pp line)
end MinkowskiSeparation.MixedGrowth.Chords

open MinkowskiSeparation.MixedGrowth.Chords
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H2_R1_H1_R1.H2 := fun _ hf _ _ zp lp line=>irrational_at_support hf zp lp line
