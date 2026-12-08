import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1_H1_R1
/-! Integer certificates for fixed local contacts. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
end MinkowskiSeparation.MixedGrowth.Chords.Swap
namespace MinkowskiSeparation.Swaps
end MinkowskiSeparation.Swaps
namespace MinkowskiSeparation.Projects
end MinkowskiSeparation.Projects
namespace MinkowskiConstruction
end MinkowskiConstruction
namespace CapturedTuple
end CapturedTuple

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
theorem root_reach : Reach root := ⟨0,0,by decide,rfl⟩
theorem left_reach {s} (h:Reach s) : Reach s.left := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i,by rw [pow_succ];omega,(mesh_left ..).symm⟩
theorem right_reach {s} (h:Reach s) : Reach s.right := by
  obtain ⟨n,i,hi,rfl⟩:=h
  exact ⟨n+1,2*i+1,by rw [pow_succ];omega,(mesh_right ..).symm⟩
structure Word where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  j : ℕ
  m : ℕ
deriving DecidableEq
def Word.act (w:Word) (s:Box) : Box :=
  ⟨s.a*w.a+s.c*w.b,s.b*w.a+s.d*w.b,s.a*w.c+s.c*w.d,s.b*w.c+s.d*w.d,s.j*w.m+w.j,s.m*w.m⟩
def Word.merge (u w:Word) : Word :=
  ⟨u.a*w.a+u.c*w.b,u.b*w.a+u.d*w.b,u.a*w.c+u.c*w.d,u.b*w.c+u.d*w.d,u.j*w.m+w.j,u.m*w.m⟩
theorem composition (u w:Word) (s:Box) : (u.merge w).act s=w.act (u.act s) := by
  unfold Word.act Word.merge
  congr 1 <;> ring
def unit : Word := ⟨1,0,0,1,0,1⟩
def lbit : Word := ⟨1,0,1,1,0,2⟩
def rbit : Word := ⟨1,1,0,1,1,2⟩
end MinkowskiSeparation.Jump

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

-- TangentContactBlocks
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
open scoped Topology
theorem fixed_cell {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Ico (0:ℝ) 1)
    (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n;i < 2^n ∧ point n i≤x ∧ x≤point n (i+1):=by
  obtain ⟨sz,loc⟩:=located_address hf ⟨unit.1,unit.2.le⟩ (by rw [fx];exact unit.1) (by rwa [fx]) n
  rw [fx] at sz loc
  exact ⟨sz,(div_le_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n)).2:ℝ))).mpr loc.1,
    (le_div_iff₀ (by exact_mod_cast positive n _ : 0 < ((vertex n (address x n+1)).2:ℝ))).mpr loc.2⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactTangentSlopes
namespace MinkowskiSeparation.MixedGrowth.Chords
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh
noncomputable def ordinate (f:ℝ→ℝ) (z:ℝ):ℝ:=f (z/(1+z))
noncomputable def weight (s:Box) (z:ℝ):ℝ:=s.b+s.d*z
noncomputable def ray (s:Box) (z:ℝ):ℝ:=Chart.frac s 1 z
theorem ray_difference {s:Box} (det:s.b*s.c=s.a*s.d+1) {r z:ℝ} (hr:weight s r≠0) (hz:weight s z≠0):
    ray s r-ray s z=(r-z)/(weight s r*weight s z):=by
  have unit:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  simp only [ray,Chart.frac,mul_one,weight] at *
  rw [div_sub_div _ _ hr hz]
  congr 1
  linear_combination (r-z)*unit
end MinkowskiSeparation.MixedGrowth.Chords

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
theorem ray_in_box {s:Box} (bp:0 < s.b) (dp:0 < s.d) (det:s.b*s.c=s.a*s.d+1)
    {r:ℝ} (rp:0 ≤ r): (s.a:ℝ)/s.b ≤ ray s r ∧ ray s r ≤ (s.c:ℝ)/s.d:=by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0 < (s.d:ℝ):=by exact_mod_cast dp
  have w:0 < (s.b:ℝ)*1+s.d*r:=by positivity
  have delta:(s.b:ℝ)*s.c=s.a*s.d+1:=by exact_mod_cast det
  unfold ray Chart.frac
  constructor
  · apply (div_le_div_iff₀ b w).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (s.b:ℝ)*s.c-s.a*s.d by linarith) rp]
  · apply (div_le_div_iff₀ w d).mpr
    linarith only [delta]
theorem fixed_interior {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n:ℕ):
    let i:=address x n
    i < 2^n ∧ point n i < x ∧ x < point n (i+1):=by
  obtain ⟨fit,L,R⟩:=fixed_cell hf unit fx nd n
  have avoid (j:ℕ) (size:j ≤ 2^n):point n j≠x:=by
    intro eq
    have v:=(mesh_value hf size).2
    rw [eq,fx] at v
    exact nd n j v
  exact ⟨fit,L.lt_of_ne (avoid _ fit.le),R.lt_of_ne (avoid _ (by omega)).symm⟩
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactReturnMatrix
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
def digitsMatrix (s:ℕ→Bool) (m:ℕ):ℕ→Word
  | 0=>Jump.unit
  | t+1=>(digitsMatrix s m t).merge (if s (m+t) then rbit else lbit)
theorem matrix_fits {x:ℝ} (xp:0 ≤ x) (m n:ℕ):
    (digitsMatrix (bit x) m n).act (mesh m (address x m))=mesh (m+n) (address x (m+n)):=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit,Word.act]
  | succ n ih=>
    rw [digitsMatrix,MinkowskiSeparation.Jump.composition,ih,←Nat.add_assoc,address_succ xp (m+n)]
    cases h:bit x (m+n)
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left]
      simp [Word.act,lbit,Box.left,Nat.mul_comm 2]
    · simp only [if_true,mesh_right]
      simp [Word.act,rbit,Box.right,Nat.mul_comm 2]
theorem matrix_scale (s:ℕ→Bool) (m n:ℕ):
    0 < (digitsMatrix s m n).a ∧ (digitsMatrix s m n).m=2^n:=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit]
  | succ n ih=>
    rw [digitsMatrix];cases h:s (m+n) <;> simp [Word.merge,lbit,rbit,ih.2,pow_succ] <;> omega
noncomputable def factor (w:Word) (u:ℝ):ℝ:=w.a+w.c*u
noncomputable def numer (w:Word) (u:ℝ):ℝ:=w.b+w.d*u
theorem param_transport {s:Box} {w:Word} {x u:ℝ} (u0:0 ≤ u) (bp:0 < (w.act s).b)
    (interior:0 < (s.c:ℝ)-s.d*x) (hit:ray (w.act s) u=x):
    factor w u*param s x=numer w u:=by
  have den:0 < ((w.act s).b:ℝ)*1+(w.act s).d*u:=by positivity
  have id:=(div_eq_iff den.ne').mp hit
  dsimp only [Word.act] at id
  push_cast at id
  unfold param factor numer
  rw [←mul_div_assoc]
  apply (div_eq_iff interior.ne').mpr
  linarith only [id]
end MinkowskiSeparation.MixedGrowth.Chords

-- ContactSecantOrder
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump
open scoped Topology
def SecantSupport (F:ℝ→ℝ) (s:Box) (z:ℝ):Prop:=∀ r:ℝ,0 ≤ r →
    F r-F z ≤ ((s.m:ℝ)/(weight s r*weight s z))*(r-z)
theorem secant_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (reach:Reach s)
    (det:s.b*s.c=s.a*s.d+1) (bp:0 < s.b) {z:ℝ} (pos:0 ≤ z)
    (equal:f (ray s z)=ray s z) (below:∀ r:ℝ,0 ≤ r → f (ray s r) ≤ ray s r):
    SecantSupport (ordinate f) s z:=by
  intro r rp
  have wr:0 < weight s r:=by unfold weight;positivity
  have wz:0 < weight s z:=by unfold weight;positivity
  have value (t:ℝ) (p:0 ≤ t):(s.m:ℝ)*f (ray s t)=s.j+ordinate f t:=
    Chart.reach_conjugacy reach f hf 1 t (by norm_num) p (by linarith)
  have L:=value r rp
  have R:=value z pos
  rw [equal] at R
  have top:=mul_le_mul_of_nonneg_left (below r rp) (Nat.cast_nonneg (α:=ℝ) s.m)
  have exact_:ordinate f r-ordinate f z ≤ s.m*(ray s r-ray s z):=by linarith only [L,R,top]
  rw [ray_difference det wr.ne' wz.ne'] at exact_
  convert exact_ using 1 <;> ring
theorem eventual_secants {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x):
    ∃ T:ℕ,∀ m≥T,let s:=mesh m (address x m);let z:=param s x
      0 < z ∧ ray s z=x ∧ SecantSupport (ordinate f) s z:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp (show {v:ℝ | f v-v ≤ f x-x}∈𝓝 x from peak)
  obtain ⟨T,ht⟩:=exists_nat_gt (1/δ)
  refine ⟨T,?_⟩
  intro m late
  let i:=address x m
  let s:=mesh m i
  obtain ⟨fit,L,R⟩:=fixed_interior hf unit fx nd m
  have bp:0 < s.b:=positive m i
  have ep:0 < s.d:=positive m (i+1)
  have det:=oriented m i fit
  obtain ⟨zp,atX⟩:=param_at_point (s:=s) bp ep L R
  refine ⟨zp,atX,secant_chart hf ⟨m,i,fit,rfl⟩ det bp zp.le (by rw [atX,fx]) ?_⟩
  intro r rp
  obtain ⟨p,q⟩:=ray_in_box bp ep det rp
  change point m i ≤ ray s r at p
  change ray s r ≤ point m (i+1) at q
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow m i fit
  have small:1/((m:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (T:ℝ)*δ:=(div_lt_iff₀ dp).mp ht
    have tm:(T:ℝ) ≤ m:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  change point m i < x at L
  change x < point m (i+1) at R
  have near:ray s r∈Metric.ball x δ:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [p,q,L,R,width,small]
  have v:=ball near
  change f (ray s r)-ray s r ≤ f x-x at v
  linarith only [v,fx]
end MinkowskiSeparation.MixedGrowth.Chords

-- PalindromicSwaps
namespace MinkowskiSeparation.Swaps
def energy (x y : ℝ) := x^2+3*x*y+y^2
def mass (b d x y : ℝ) := b*x+d*y
end MinkowskiSeparation.Swaps

-- ActualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiSeparation.Swaps MinkowskiSeparation.Jump
noncomputable def u01 (z:ℝ):ℝ:=(1+z)/(2+z)
noncomputable def u10 (z:ℝ):ℝ:=(1+2*z)/(1+z)
noncomputable def leftMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (2+z) (1+z)
noncomputable def rightMass (s:Box) (z:ℝ):ℝ:=mass s.b s.d (1+z) (1+2*z)
noncomputable def pairMass (s:Box) (z:ℝ):ℝ:=leftMass s z*rightMass s z
theorem ordinate_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {z:ℝ} (zp:0≤ z) :
    ordinate f (u10 z)-ordinate f (u01 z)=1/4 := by
  have small:=Chart.reach_conjugacy (right_reach (left_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have large:=Chart.reach_conjugacy (left_reach (right_reach root_reach)) f hf 1 z (by norm_num) zp (by linarith)
  have L:(u01 z)/(1+u01 z)=Chart.frac root.left.right 1 z:=by
    dsimp [u01,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  have R:(u10 z)/(1+u10 z)=Chart.frac root.right.left 1 z:=by
    dsimp [u10,Chart.frac,root,Box.left,Box.right]
    norm_num
    field_simp;ring
  unfold ordinate;rw [L,R]
  norm_num [root,Box.left,Box.right] at small large ⊢
  linarith only [small,large]
theorem scale_gap (s:Box) {z:ℝ} (zp:0≤ z) (bp:0 < s.b) :
    ((s.m:ℝ)/(weight s (u10 z)*weight s (u01 z)))*(u10 z-u01 z)=s.m*energy 1 z/pairMass s z := by
  have b:0 < (s.b:ℝ):=by exact_mod_cast bp
  have d:0≤(s.d:ℝ):=by positivity
  have x:0 < 1+z:=by linarith
  have y:0 < 2+z:=by linarith
  have w:0 < 1+2*z:=by linarith
  have l:0 < weight s (u01 z):=by unfold weight u01;positivity
  have r:0 < weight s (u10 z):=by unfold weight u10;positivity
  have leq:weight s (u01 z)*(2+z)=leftMass s z:=by
    unfold weight u01 leftMass mass;field_simp
  have req:weight s (u10 z)*(1+z)=rightMass s z:=by
    unfold weight u10 rightMass mass;field_simp
  have num:(u10 z-u01 z)*((2+z)*(1+z))=energy 1 z:=by
    unfold u10 u01 energy;field_simp;ring
  unfold pairMass
  rw [←leq,←req,←num]
  field_simp
theorem peak_swap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {s:Box} (bp:0 < s.b) {z:ℝ} (zp:0≤ z) :
    (SecantSupport (ordinate f) s (u01 z) → pairMass s z ≤ 4*s.m*energy 1 z) ∧
    (SecantSupport (ordinate f) s (u10 z) → 4*s.m*energy 1 z ≤ pairMass s z) := by
  have masspos:0 < pairMass s z:=by
    have b:0 < (s.b:ℝ):=by exact_mod_cast bp
    unfold pairMass leftMass rightMass mass;positivity
  have delta:=ordinate_gap hf zp
  have coeff:=scale_gap s zp bp
  constructor
  · intro peak
    have v:=peak (u10 z) (by unfold u10;positivity)
    rw [delta,coeff] at v
    linarith only [(le_div_iff₀ masspos).mp v]
  · intro peak
    have v:=peak (u01 z) (by unfold u01;positivity)
    rw [mul_comm (weight s (u01 z)),show u01 z-u10 z= -(u10 z-u01 z) by ring,mul_neg,coeff] at v
    have z:s.m*energy 1 z/pairMass s z ≤ 1/4:=by linarith only [v,delta]
    linarith only [(div_le_iff₀ masspos).mp z]
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- EventualPeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Swaps MinkowskiSeparation.Jump
noncomputable def cellAt (x:ℝ) (n:ℕ) : Box:=mesh n (address x n)
noncomputable def tailAt (x:ℝ) (n:ℕ) : ℝ:=param (cellAt x (n+2)) x
def swapConditions (x:ℝ) : Prop :=
  ∃ T:ℕ,∀ n≥T,let s:=cellAt x n;let z:=tailAt x n
    0< z ∧ (bit x n=false → bit x (n+1)=true → pairMass s z≤4*s.m*energy 1 z) ∧
    (bit x n=true → bit x (n+1)=false → 4*s.m*energy 1 z≤ pairMass s z)
theorem peak_conditions {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (peak:IsLocalMax (fun t=>f t-t) x) :
    swapConditions x := by
  obtain ⟨T,support⟩:=eventual_secants hf unit fx nd peak
  refine ⟨T,?_⟩
  intro n late
  let s:=cellAt x n
  let z:=tailAt x n
  let w:=digitsMatrix (bit x) n 2
  obtain ⟨_,_,sec⟩:=support n late
  obtain ⟨zp,ray_,_⟩:=support (n+2) (by omega)
  change 0 < z at zp
  change SecantSupport (ordinate f) s (param s x) at sec
  have hit:w.act s=cellAt x (n+2):=matrix_fits unit.1 n 2
  have bp:0 < s.b:=positive n (address x n)
  have dp:0 < (s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  have far:0 < (w.act s).b:=by rw [hit];exact positive _ _
  have interior:0 < (s.c:ℝ)-s.d*x:=by
    have right: x < (s.c:ℝ)/s.d:=(fixed_interior hf unit fx nd n).2.2
    linarith only [(lt_div_iff₀ dp).mp right]
  have id:=param_transport (s:=s) (w:=w) (x:=x) zp.le far interior (by rw [hit];exact ray_)
  change 0 < z ∧ _ ∧ _
  refine ⟨zp,?_,?_⟩
  · intro a b
    have eq:w=lbit.merge rbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,lbit]
    rw [eq] at id
    have e:param s x=u01 z:=by
      apply (eq_div_iff (by dsimp[u01];positivity : 2+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).1 sec
  · intro a b
    have eq:w=rbit.merge lbit:=by
      dsimp [w,digitsMatrix];simp [a,b,Word.merge,Jump.unit,rbit]
    rw [eq] at id
    have e:param s x=u10 z:=by
      apply (eq_div_iff (by positivity : 1+z≠0)).mpr
      simp [factor,numer,Word.merge,lbit,rbit] at id
      linarith only [id]
    rw [e] at sec
    exact (peak_swap hf bp zp.le).2 sec
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- SwapConePositivity
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open Filter Set
open scoped Topology
def form (A B C u v:ℝ) : ℝ:=A*u^2+B*u*v+C*v^2
theorem axis_nonnegative (A B C:ℝ) (h:∀ t:ℝ,0 < t → 0 < form A B C 1 t) : 0≤ A := by
  have lim:Tendsto (fun t:ℝ=>form A B C 1 t) (𝓝[>] (0:ℝ)) (𝓝 (form A B C 1 0)):=by
    apply ContinuousWithinAt.tendsto
    unfold form;fun_prop
  have pos:∀ᶠ t in 𝓝[>] (0:ℝ),0≤ form A B C 1 t:=
    Filter.mem_of_superset self_mem_nhdsWithin (fun t ht=>(h t ht).le)
  have v:=ge_of_tendsto lim pos
  simpa [form] using v
theorem strict_quadratic (A B C:ℝ) :
    (∀ u v:ℝ,0 < u → 0 < v → 0 < form A B C u v) ↔
    0≤ A ∧ 0≤ C ∧ ((0≤ B ∧ 0 < A+B+C) ∨ B^2 < 4*A*C) := by
  constructor
  · intro h
    have left:=axis_nonnegative A B C (fun t ht=>h 1 t (by norm_num) ht)
    have right:=axis_nonnegative C B A (fun t ht=>by
      have q:=h t 1 ht (by norm_num);unfold form at *;linarith only [q])
    refine ⟨left,right,?_⟩
    rcases le_or_gt 0 B with pos|neg
    · exact Or.inl ⟨pos,by simpa [form] using h 1 1 (by norm_num) (by norm_num)⟩
    · right
      have cp:0 < C:=by
        by_contra! z
        have eq:C=0:=by linarith
        let v:=(A+1)/(-B)
        have vp:0 < v:=div_pos (by linarith only [left]) (neg_pos.mpr neg)
        have bad:=h 1 v (by norm_num) vp
        have id:(-B)*v=A+1:=by dsimp[v];field_simp [ne_of_lt neg]
        simp only [form,one_pow,mul_one,eq,zero_mul,add_zero] at bad
        linarith only [bad,id]
      have val:=h (2*C) (-B) (by positivity) (neg_pos.mpr neg)
      have id:form A B C (2*C) (-B)=C*(4*A*C-B^2):=by unfold form;ring
      rw [id] at val
      exact sub_pos.mp ((mul_pos_iff_of_pos_left cp).mp val)
  · rintro ⟨a,c,good⟩ u v up vp
    rcases good with ⟨b,nonzero⟩|disc
    · have X:=mul_nonneg a (sq_nonneg u)
      have Y:=mul_nonneg (mul_nonneg b up.le) vp.le
      have Z:=mul_nonneg c (sq_nonneg v)
      unfold form
      rcases lt_or_eq_of_le a with ap|az
      · linarith only [mul_pos ap (sq_pos_of_pos up),Y,Z]
      rcases lt_or_eq_of_le c with cp|cz
      · linarith only [mul_pos cp (sq_pos_of_pos vp),Y,X]
      have bp:0 < B:=by linarith only [az,cz,nonzero]
      linarith only [mul_pos (mul_pos bp up) vp,X,Z]
    · have cp:0 < C:=by
        by_contra! z
        have e:C=0:=by linarith
        rw [e,mul_zero] at disc;linarith only [sq_nonneg B,disc]
      have id:4*C*form A B C u v=(2*C*v+B*u)^2+(4*A*C-B^2)*u^2:=by unfold form;ring
      have good:=mul_pos (sub_pos.mpr disc) (sq_pos_of_pos up)
      exact (mul_pos_iff_of_pos_left (show 0 < 4*C by positivity)).mp (by
        rw [id];linarith only [sq_nonneg (2*C*v+B*u),good])
def strictCone (A B C:ℤ) : Bool :=
  decide (0≤ A ∧ 0≤ C ∧ ((0≤ B ∧ 0 < A+B+C) ∨ B^2 < 4*A*C))
theorem strictCone_iff (A B C:ℤ) : strictCone A B C=true ↔
    ∀ u v:ℝ,0 < u → 0 < v → 0 < form A B C u v := by
  rw [strict_quadratic,strictCone,decide_eq_true_eq]
  norm_cast
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- FiniteSwapCertificate
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open MinkowskiSeparation.Swaps MinkowskiSeparation.Jump
structure Quadratic where
  A : ℤ
  B : ℤ
  C : ℤ
deriving DecidableEq, Repr
noncomputable def Quadratic.eval (q:Quadratic) (u v:ℝ):ℝ:=form q.A q.B q.C u v
def Quadratic.positive (q:Quadratic):Bool:=strictCone q.A q.B q.C
def Quadratic.neg (q:Quadratic):Quadratic:=⟨-q.A,-q.B,-q.C⟩
def baseForm (b d M:ℤ) : Quadratic :=
  ⟨(2*b+d)*(b+d)-4*M,(2*b+d)*(b+2*d)+(b+d)^2-12*M,(b+d)*(b+2*d)-4*M⟩
def Quadratic.restrict (q:Quadratic) (a b c d:ℤ) : Quadratic :=
  ⟨q.A*a^2+q.B*a*b+q.C*b^2,2*q.A*a*c+q.B*(a*d+b*c)+2*q.C*b*d,
    q.A*c^2+q.B*c*d+q.C*d^2⟩
theorem eval_restrict (q:Quadratic) (a b c d:ℤ) (u v:ℝ) :
    (q.restrict a b c d).eval u v=q.eval (a*u+c*v) (b*u+d*v) := by
  unfold Quadratic.eval Quadratic.restrict form;push_cast;ring
theorem eval_neg (q:Quadratic) (u v:ℝ) : q.neg.eval u v= -q.eval u v := by
  unfold Quadratic.neg Quadratic.eval form;push_cast;ring
noncomputable def swapDifference (s:Box) (u v:ℝ):ℝ :=
  mass s.b s.d (2*u+v) (u+v)*mass s.b s.d (u+v) (u+2*v)-4*s.m*energy u v
theorem eval_base (s:Box) (u v:ℝ) :
    (baseForm s.b s.d s.m).eval u v=swapDifference s u v := by
  unfold baseForm Quadratic.eval swapDifference mass energy form;push_cast;ring
theorem value_at_unit (s:Box) (z:ℝ) :
    swapDifference s 1 z=pairMass s z-4*s.m*energy 1 z := by
  unfold swapDifference pairMass leftMass rightMass mass;ring
def forbidden01 (s:Box) (w:Word) : Bool :=
  ((baseForm s.b s.d s.m).restrict w.a w.b w.c w.d).positive
def forbidden10 (s:Box) (w:Word) : Bool :=
  ((baseForm s.b s.d s.m).restrict w.a w.b w.c w.d).neg.positive
theorem finite_swap_test (s:Box) (w:Word) :
    (forbidden01 s w=true ↔ ∀ u v:ℝ,0 < u → 0 < v →
      0 < swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)) ∧
    (forbidden10 s w=true ↔ ∀ u v:ℝ,0 < u → 0 < v →
      swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v) < 0) := by
  let q:=(baseForm s.b s.d s.m).restrict w.a w.b w.c w.d
  have H (p:Quadratic) : p.positive=true ↔ ∀ u v:ℝ,0< u → 0< v → 0< p.eval u v:=strictCone_iff ..
  have val (u v:ℝ):q.eval u v=swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v):=by
    dsimp only [q];rw [eval_restrict,eval_base];push_cast;rfl
  change (q.positive=true ↔ _) ∧ (q.neg.positive=true ↔ _)
  rw [H,H]
  simp [eval_neg,val]
theorem exists_allowed (s:Box) (w:Word) :
    (forbidden01 s w=false ↔ ∃ u v:ℝ,0 < u ∧ 0 < v ∧
      swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)≤0) ∧
    (forbidden10 s w=false ↔ ∃ u v:ℝ,0 < u ∧ 0 < v ∧
      0≤ swapDifference s (w.a*u+w.c*v) (w.b*u+w.d*v)) := by
  obtain ⟨a,b⟩:=finite_swap_test s w
  simp only [Bool.eq_false_iff,ne_eq] 
  rw [a,b]
  push_neg
  tauto
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- FinitePeakSwaps
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Jump MinkowskiSeparation.Swaps
theorem homogeneous_difference (s:Box) (X t:ℝ) :
    swapDifference s X (X*t)=X^2*swapDifference s 1 t := by
  unfold swapDifference mass energy;ring
theorem future_coordinates {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (unit:x∈Ico (0:ℝ) 1) (fx:f x=x) (nd:Nondyadic x) (n k:ℕ) :
    let w:=digitsMatrix (bit x) n k
    let z:=param (cellAt x (n+k)) x
    0 < z ∧ 0 < (w.a:ℝ)+w.c*z ∧
      ((w.a:ℝ)+w.c*z)*param (cellAt x n) x=(w.b:ℝ)+w.d*z := by
  let s:=cellAt x n
  let w:=digitsMatrix (bit x) n k
  let z:=param (cellAt x (n+k)) x
  have cell:w.act s=cellAt x (n+k):=matrix_fits unit.1 n k
  have bp:0 < (cellAt x (n+k)).b:=positive .. 
  have dp:0 < (cellAt x (n+k)).d:=positive ..
  obtain ⟨_,lo,hi⟩:=fixed_interior hf unit fx nd (n+k)
  obtain ⟨zp,root⟩:=param_at_point (s:=cellAt x (n+k)) bp dp lo hi
  change 0 < z at zp
  have D:0 < (s.d:ℝ):=by exact_mod_cast positive n (address x n+1)
  have top:x < (s.c:ℝ)/s.d:=(fixed_interior hf unit fx nd n).2.2
  have inside:0 < (s.c:ℝ)-s.d*x:=by linarith only [(lt_div_iff₀ D).mp top]
  have a:0 < (w.a:ℝ):=by exact_mod_cast (matrix_scale (bit x) n k).1
  refine ⟨zp,by change 0 < (w.a:ℝ)+w.c*z;positivity,?_⟩
  exact param_transport (w:=w) (s:=s) (u:=z) zp.le (cell ▸ bp) inside (cell ▸ root)
def finiteSwapConditions (y:ℝ) : Prop :=
  ∃ T:ℕ,∀ n≥T,∀ k:ℕ,let s:=cellAt y n;let w:=digitsMatrix (bit y) (n+2) k
    (bit y n=false → bit y (n+1)=true → forbidden01 s w=false) ∧
    (bit y n=true → bit y (n+1)=false → forbidden10 s w=false)
theorem all_finite_swaps {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (fy:f y=y) (nd:Nondyadic y) (actual:swapConditions y) :
    finiteSwapConditions y := by
  obtain ⟨T,all_⟩:=actual
  refine ⟨T,?_⟩
  intro n late k
  let s:=cellAt y n
  let w:=digitsMatrix (bit y) (n+2) k
  let u:=param (cellAt y (n+2+k)) y
  let z:=tailAt y n
  let X:ℝ:=w.a+w.c*u
  obtain ⟨up,xp,id⟩:=future_coordinates hf unit fy nd (n+2) k
  change 0 < u at up
  change 0 < X at xp
  change X*z=(w.b:ℝ)+w.d*u at id
  have val:swapDifference s ((w.a:ℝ)*1+w.c*u) ((w.b:ℝ)*1+w.d*u) =
      X^2*(pairMass s z-4*s.m*energy 1 z):=by
    rw [mul_one,mul_one,←id]
    change swapDifference s X (X*z)=_
    rw [homogeneous_difference,value_at_unit]
  obtain ⟨_,L,R⟩:=all_ n late
  constructor
  · intro first second
    apply (exists_allowed s w).1.mpr
    refine ⟨1,u,by norm_num,up,?_⟩
    rw [val];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (L first second))
  · intro first second
    apply (exists_allowed s w).2.mpr
    refine ⟨1,u,by norm_num,up,?_⟩
    rw [val];exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (R first second))
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- SevenPointBadApproximation
namespace MinkowskiSeparation.MixedGrowth
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Bisection
def BadlyApproximable (x:ℝ):Prop:=∃ c:ℝ,0<c ∧ ∀ p:ℤ,∀ q:ℕ,0<q →
  c≤(q:ℝ)^2*|x-(p:ℝ)/q|
end MinkowskiSeparation.MixedGrowth

-- SignedRowReversal
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Bisection
open scoped Topology
theorem row_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {U:Set ℝ} (near:U∈𝓝 x):∃ N:ℕ,∀ n≥N,∃ i:ℕ,i < 2^n ∧ point n i∈U:=by
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp near
  obtain ⟨N,hn⟩:=exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro n late
  obtain ⟨i,fit,L,R,_,_⟩:=locate hf unit n
  have width:=MinkowskiLocalSlopes.Mesh.Orbit.narrow n i fit
  have small:1/((n:ℝ)+1) < δ:=(div_lt_iff₀ (by positivity)).mpr (by
    have g:1 < (N:ℝ)*δ:=(div_lt_iff₀ dp).mp hn
    have tm:(N:ℝ) ≤ n:=by exact_mod_cast late
    nlinarith only [g,mul_le_mul_of_nonneg_right tm dp.le,dp])
  refine ⟨i,fit,ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith only [L,R,width,small,dp]
end MinkowskiSeparation.MixedGrowth.Chords

-- ArithmeticPeakCells
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set Filter
open scoped Topology
def gridFixed (y:ℝ) : Prop :=
  ∀ n:ℕ,let i:=address y n;point n i ≤ y ∧ y ≤ point n (i+1)
def gridPeak (y:ℝ) : Prop :=
  ∃ ε:ℝ,0 < ε ∧ ∀ n j:ℕ,j≤2^n → |point n j-y|< ε →
    (j:ℝ)/(2:ℝ)^n ≤ point n j
theorem grid_fixed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ico (0:ℝ) 1) (nd:Nondyadic y) : gridFixed y ↔ f y=y := by
  constructor
  · intro cells
    by_contra ne
    obtain ⟨k,large⟩:=pow_unbounded_of_one_lt (1/|f y-y|) (by norm_num : (1:ℝ)<2)
    let i:=address y k
    have fit:i<2^k:=by
      unfold i address
      apply (Nat.floor_lt (mul_nonneg (by positivity) unit.1)).mpr
      push_cast;simpa using mul_lt_mul_of_pos_left unit.2 (show 0<(2:ℝ)^k by positivity)
    have D:0 < (2:ℝ)^k:=by positivity
    obtain ⟨lo,hi⟩:=cells k
    obtain ⟨l,vl⟩:=mesh_value hf fit.le
    obtain ⟨r,vr⟩:=mesh_value hf (show i+1≤2^k by omega)
    have a:=Orbit.increasing hf l ⟨unit.1,unit.2.le⟩ lo
    have b:=Orbit.increasing hf ⟨unit.1,unit.2.le⟩ r hi
    rw [vl] at a;rw [vr] at b
    have al:=(div_le_iff₀ D).mp a
    have bl:=(le_div_iff₀ D).mp b
    have loc:=cell_address unit.1 k
    change (i:ℝ)≤(2:ℝ)^k*y ∧ (2:ℝ)^k*y< i+1 at loc
    push_cast at bl
    have cap:|f y-y| *(2:ℝ)^k≤1:=by
      rw [←abs_of_pos D,←abs_mul,abs_le];constructor <;> nlinarith only [al,bl,loc.1,loc.2]
    have g:1<((2:ℝ)^k)*|f y-y|:=(div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp large
    linarith only [cap,g]
  · intro fy n;exact (fixed_cell hf unit fy nd n).2
theorem grid_peak_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {y:ℝ}
    (unit:y∈Ioo (0:ℝ) 1) (fy:f y=y) : gridPeak y ↔ IsLocalMax (fun t=>f t-t) y := by
  constructor
  · rintro ⟨ε,ep,hold⟩
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨min ε (min y (1-y)),lt_min ep (lt_min unit.1 (by linarith [unit.2])),?_⟩
    intro x near
    rw [Real.dist_eq] at near
    have xe:|x-y|< ε:=near.trans_le (min_le_left ..)
    have xx:=near.trans_le (min_le_right ..)
    have lo:=abs_lt.mp (xx.trans_le (min_le_left ..))
    have hi:=abs_lt.mp (xx.trans_le (min_le_right ..))
    have dom:x∈Ioo (0:ℝ) 1:=⟨by linarith only [lo.1],by linarith only [hi.2]⟩
    change f x-x ≤ f y-y
    rw [fy,sub_self,sub_nonpos]
    by_contra! above
    have cf:ContinuousAt f x:=hf.1.continuousAt (Icc_mem_nhds dom.1 dom.2)
    have range_:Metric.ball y ε∈𝓝 x:=Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,Real.dist_eq] using xe)
    have good:{t:ℝ|t∈Metric.ball y ε ∧ t< f t}∈𝓝 x:=inter_mem range_ (continuousAt_id.eventually_lt cf above)
    obtain ⟨N,rows⟩:=row_at hf ⟨dom.1.le,dom.2.le⟩ good
    obtain ⟨j,fit,close_,bad⟩:=rows N le_rfl
    have ok:=hold N j fit.le (by simpa [Metric.mem_ball,Real.dist_eq] using close_)
    have v:=(mesh_value hf fit.le).2
    rw [v] at bad
    exact (not_lt_of_ge ok) bad
  · intro peak
    obtain ⟨ε,ep,all_⟩:=Metric.mem_nhds_iff.mp (show {t:ℝ|f t-t≤ f y-y}∈𝓝 y from peak)
    refine ⟨ε,ep,?_⟩
    intro n j fit near
    have val:=all_ (show point n j∈Metric.ball y ε by simpa [Metric.mem_ball,Real.dist_eq] using near)
    change f (point n j)-point n j≤ f y-y at val
    rw [(mesh_value hf fit).2,fy] at val;linarith only [val]
end MinkowskiSeparation.MixedGrowth.Chords.Swap

-- IntegerPeakFilter
namespace MinkowskiSeparation.MixedGrowth.Chords.Swap
open OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh Set MinkowskiSeparation.Jump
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
end MinkowskiSeparation.MixedGrowth.Chords.Swap
namespace PeakFilterRow
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem eq_row (n j:ℕ) : V n j=MinkowskiLocalSlopes.Mesh.vertex n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    change (if j%2=0 then V n (j/2) else ((V n (j/2)).1+(V n (j/2+1)).1,(V n (j/2)).2+(V n (j/2+1)).2))=_
    rw [MinkowskiLocalSlopes.Mesh.vertex,ih,ih];rfl
noncomputable def pt (n j:ℕ):ℝ:=((V n j).1:ℝ)/(V n j).2
theorem pt_eq (n j:ℕ):pt n j=MinkowskiLocalSlopes.Mesh.point n j:=by simp [pt,eq_row,MinkowskiLocalSlopes.Mesh.point]
end PeakFilterRow
open Set MinkowskiSeparation.MixedGrowth MinkowskiSeparation.MixedGrowth.Chords MinkowskiSeparation.MixedGrowth.Chords.Swap
open MinkowskiLocalSlopes.Mesh

theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H2_R2_H1_R1_H1_R1.H3 := by
  intro f hf y yu bad match_ peak
  have fixed:gridFixed y:=by
    intro n;have v:=match_ n
    change PeakFilterRow.pt n (address y n)≤y ∧ y≤PeakFilterRow.pt n (address y n+1) at v
    simpa only [PeakFilterRow.pt_eq] using v
  have pk:gridPeak y:=by
    obtain ⟨ε,ep,all_⟩:=peak;refine ⟨ε,ep,?_⟩
    intro n j fit;have v:=all_ n j fit
    change |PeakFilterRow.pt n j-y|<ε → (j:ℝ)/(2:ℝ)^n≤PeakFilterRow.pt n j at v
    simpa only [PeakFilterRow.pt_eq] using v
  obtain ⟨T,check⟩:=swaps_of_grid hf yu bad fixed pk
  refine ⟨T,?_⟩;intro n late k
  let i:=address y n;let w:=digitFrame (bit y) (n+2) k
  let s:=cellAt y n;let W:=digitsMatrix (bit y) (n+2) k
  change (bit y n=false → bit y (n+1)=true → signedCone (PeakFilterRow.V n i).2 (PeakFilterRow.V n (i+1)).2 ((2^n:ℕ):ℤ) w 1=false) ∧
    (bit y n=true → bit y (n+1)=false → signedCone (PeakFilterRow.V n i).2 (PeakFilterRow.V n (i+1)).2 ((2^n:ℕ):ℤ) w (-1)=false)
  simp only [PeakFilterRow.eq_row]
  have fr:w=entries W:=frame_correct .. 
  rw [fr]
  change (bit y n=false → bit y (n+1)=true → signedCone s.b s.d s.m (entries W) 1=false) ∧
    (bit y n=true → bit y (n+1)=false → signedCone s.b s.d s.m (entries W) (-1)=false)
  rw [(polarization s W).1,(polarization s W).2]
  exact check n late k
