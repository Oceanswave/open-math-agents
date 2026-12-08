import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1
/-! Farey and dyadic certificates for two consecutive displacements. Credit: @Oceanswave. -/
namespace MinkowskiSeparation.CenterGrowth
end MinkowskiSeparation.CenterGrowth
namespace MinkowskiSeparation.MixedGrowth
end MinkowskiSeparation.MixedGrowth
namespace MinkowskiSeparation.Bisection
end MinkowskiSeparation.Bisection
namespace MinkowskiSeparation.Jump
end MinkowskiSeparation.Jump
namespace MinkowskiSeparation.MixedGrowth.Chords
end MinkowskiSeparation.MixedGrowth.Chords
namespace MinkowskiSeparation.Projects
end MinkowskiSeparation.Projects
namespace MinkowskiSeparation.Bisection.GlobalReturn
end MinkowskiSeparation.Bisection.GlobalReturn
namespace MinkowskiSeparation.Bisection.Fourfold
end MinkowskiSeparation.Bisection.Fourfold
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

-- CenterGrowth
namespace MinkowskiLocalSlopes.Mesh
def den (n j : ℕ) := (vertex n j).2
end MinkowskiLocalSlopes.Mesh

-- FourfoldWidths
namespace MinkowskiSeparation.Bisection.Fourfold
open Set MinkowskiLocalSlopes.Mesh MinkowskiSeparation.CenterGrowth OMA.S_oeis_a048820
theorem den_even (n i:ℕ):den (n+1) (2*i)=den n i:=by unfold den;rw [even_vertex]
theorem den_mid (n i:ℕ):den (n+1) (2*i+1)=den n i+den n (i+1):=by unfold den;rw [odd_vertex];rfl
end MinkowskiSeparation.Bisection.Fourfold

-- OneSidedBirthBound
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set
theorem birth_neighbors {n j q:ℕ} (sz:j<2^n) (center:den (n+1) (2*j+1)=q):
    let N:=n+1;let i:=2*j
    i+2≤2^N ∧ den N i≤q ∧ den N (i+2)≤q:=by
  rw [den_mid] at center
  dsimp only
  rw [den_even,show 2*j+2=2*(j+1) by omega,den_even,pow_succ]
  omega
end MinkowskiSeparation.MixedGrowth

-- DyadicFanCoordinates
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def fanNeighbor (v w:Frac) (t:ℕ):Frac:=(v.1+t*w.1,v.2+t*w.2)
theorem fan_vertices (n i t:ℕ):let j:=2^t*(i+1)
    vertex (n+t) (j-1)=fanNeighbor (vertex n i) (vertex n (i+1)) t ∧
    vertex (n+t) j=vertex n (i+1) ∧
    vertex (n+t) (j+1)=fanNeighbor (vertex n (i+2)) (vertex n (i+1)) t:=by
  induction t with
  | zero=>simp [fanNeighbor]
  | succ t ih=>
    let j:=2^t*(i+1)
    obtain ⟨l,c,r⟩:=ih
    have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have id:2^(t+1)*(i+1)=2*j:=by dsimp [j];rw [pow_succ];ring
    change vertex (n+t) (j-1)=_ at l
    change vertex (n+t) j=_ at c
    change vertex (n+t) (j+1)=_ at r
    dsimp only
    rw [id,←Nat.add_assoc,show 2*j-1=2*(j-1)+1 by omega,odd_vertex,even_vertex,odd_vertex,
      show j-1+1=j by omega,l,c,r]
    simp [add,fanNeighbor,Nat.succ_mul] <;> omega
def dyadicFanTest (n i:ℕ):Prop:=
  let p:=i+1
  let Q:ℕ:=2^n
  let m:=2*n+3
  let v:=vertex n p
  let L:=fanNeighbor (vertex n i) v m
  let R:=fanNeighbor (vertex n (i+2)) v m
  p<Q ∧ p.Coprime Q ∧ 5*Q<12*p ∧ 7*p<3*Q ∧ L.1*Q<p*L.2 ∧ p*R.2<R.1*Q
theorem before_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):f x<(j:ℝ)/2^m ↔ x<point m j:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf dom unit no
    linarith only [value,h,le]
  · intro h
    have le:=(Orbit.increasing hf unit dom h.le).trans_eq value
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq))
theorem after_mesh_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} (unit:x∈Icc (0:ℝ) 1)
    {m j:ℕ} (fit:j≤2^m):(j:ℝ)/2^m<f x ↔ point m j<x:=by
  obtain ⟨dom,value⟩:=mesh_value hf fit
  constructor
  · intro h;by_contra! no
    have le:=Orbit.increasing hf unit dom no
    linarith only [value,h,le]
  · intro h
    have le:=value ▸ Orbit.increasing hf dom unit h.le
    exact lt_of_le_of_ne le (fun eq=>h.ne (Orbit.dyadic_fiber hf unit m j eq.symm).symm)
theorem dyadic_fan_gap_at {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (inside:i+1<2^n) (t:ℕ):
    let p:=i+1
    let Q:ℕ:=2^n
    let r:ℝ:=(p:ℝ)/(Q:ℝ)
    let v:=vertex n p
    let l:=fanNeighbor (vertex n i) v t
    let u:=fanNeighbor (vertex n (i+2)) v t
    |f r-r|<1/(2:ℝ)^(n+t) ↔ l.1*Q<p*l.2 ∧ p*u.2<u.1*Q:=by
  let p:=i+1
  let Q:ℕ:=2^n
  let m:=n+t
  let j:=2^t*p
  let r:ℝ:=(p:ℝ)/(Q:ℝ)
  have Qp:0<(Q:ℝ):=by dsimp [Q];positivity
  have P:0 < (2:ℝ)^m:=by positivity
  have jp:0 < j:=Nat.mul_pos (Nat.two_pow_pos _) (by dsimp [p];omega)
  have jfit:j+1≤2^m:=by
    have cap:=Nat.mul_le_mul_left (2^t) (show p+1≤2^n from inside)
    change 2^t*p+1≤2^(n+t)
    rw [pow_add 2 n t,Nat.mul_comm (2^n)]
    rw [Nat.mul_add,Nat.mul_one] at cap
    have T:=Nat.two_pow_pos t
    omega
  have unit:r∈Icc (0:ℝ) 1:=⟨by dsimp [r];positivity,(div_le_one Qp).mpr (by exact_mod_cast inside.le)⟩
  have center:(j:ℝ)/2^m=r:=by
    change ((2^t*p:ℕ):ℝ)/2^(n+t)=(p:ℝ)/(2^n:ℕ)
    push_cast;rw [pow_add (2:ℝ) n t];field_simp
  have lo:((j-1:ℕ):ℝ)/2^m=r-1/2^m:=by rw [←center,Nat.cast_sub jp,Nat.cast_one,sub_div]
  have hi:((j+1:ℕ):ℝ)/2^m=r+1/2^m:=by rw [←center,Nat.cast_add,Nat.cast_one,add_div]
  obtain ⟨vl,_,vr⟩:=fan_vertices n i t
  change vertex m (j-1)=_ at vl
  change vertex m (j+1)=_ at vr
  have Lp:0<((vertex m (j-1)).2:ℝ):=by exact_mod_cast positive m (j-1)
  have Rp:0<((vertex m (j+1)).2:ℝ):=by exact_mod_cast positive m (j+1)
  have hg:|f r-r|<1/(2:ℝ)^m ↔ ((j-1:ℕ):ℝ)/2^m<f r ∧ f r<((j+1:ℕ):ℝ)/2^m:=by
    rw [abs_lt,lo,hi];constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  change |f r-r|<1/(2:ℝ)^m ↔ _
  rw [hg,after_mesh_iff hf unit (show j-1≤2^m by omega),before_mesh_iff hf unit jfit]
  unfold point
  rw [div_lt_div_iff₀ Lp Qp,div_lt_div_iff₀ Qp Rp,vl,vr]
  exact_mod_cast Iff.rfl
theorem dyadic_fan_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {n i:ℕ} (inside:i+1<2^n):
    let p:=i+1
    let Q:ℕ:=2^n
    let t:=2*n+3
    let r:ℝ:=(p:ℝ)/(Q:ℝ)
    let v:=vertex n p
    let l:=fanNeighbor (vertex n i) v t
    let u:=fanNeighbor (vertex n (i+2)) v t
    |f r-r|<1/(8*(Q:ℝ)^3) ↔ l.1*Q<p*l.2 ∧ p*u.2<u.1*Q:=by
  have scale:(2:ℝ)^(n+(2*n+3))=8*((2^n:ℕ):ℝ)^3:=by
    push_cast;rw [show n+(2*n+3)=n*3+3 by omega,pow_add,pow_mul];norm_num;ring
  simpa only [scale] using dyadic_fan_gap_at hf inside (2*n+3)
end MinkowskiSeparation.MixedGrowth

-- SignedDyadicFans
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection
def fanResidual (n i:ℕ):ℤ:=(i+1:ℕ)*(den n (i+1):ℤ)-(2:ℤ)^n*(vertex n (i+1)).1
theorem signed_strip {a b u v c d j Q t:ℤ} (vp:0<v) (left:b*u-a*v=1) (right:v*c-u*d=1):
    (a+t*u)*Q<j*(b+t*v) ∧ j*(d+t*v)<(c+t*u)*Q ↔
    -Q<(b+t*v)*(j*v-Q*u) ∧ (d+t*v)*(j*v-Q*u)<Q:=by
  have l:(j*(b+t*v)-(a+t*u)*Q)*v=Q+(b+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) left]
  have r:((c+t*u)*Q-j*(d+t*v))*v=Q-(d+t*v)*(j*v-Q*u):=by nlinarith only [congrArg (fun x:ℤ=>Q*x) right]
  constructor
  · rintro ⟨lo,hi⟩
    have A:=mul_pos (sub_pos.mpr lo) vp
    have B:=mul_pos (sub_pos.mpr hi) vp
    rw [l] at A;rw [r] at B;omega
  · rintro ⟨lo,hi⟩
    have A:0<(j*(b+t*v)-(a+t*u)*Q)*v:=by rw [l];omega
    have B:0<((c+t*u)*Q-j*(d+t*v))*v:=by rw [r];omega
    exact ⟨sub_pos.mp (pos_of_mul_pos_left A vp.le),sub_pos.mp (pos_of_mul_pos_left B vp.le)⟩
theorem signed_fan_iff {n i:ℕ} (fit:i+1<2^n) (cop:(i+1).Coprime (2^n))
    (lo:5*2^n<12*(i+1)) (hi:7*(i+1)<3*2^n):
    dyadicFanTest n i ↔
      -(2:ℤ)^n<(den n i+(2*(n:ℤ)+3)*den n (i+1))*fanResidual n i ∧
      (den n (i+2)+(2*(n:ℤ)+3)*den n (i+1))*fanResidual n i<(2:ℤ)^n:=by
  let b:=vertex n i
  let v:=vertex n (i+1)
  let d:=vertex n (i+2)
  have L:(b.2:ℤ)*v.1-b.1*v.2=1:=by
    have h:(b.2:ℤ)*v.1=b.1*v.2+1:=by exact_mod_cast oriented n i (by omega)
    omega
  have R:(v.2:ℤ)*d.1-v.1*d.2=1:=by
    have h:(v.2:ℤ)*d.1=v.1*d.2+1:=by exact_mod_cast oriented n (i+1) fit
    omega
  have vp:0<(v.2:ℤ):=by exact_mod_cast positive n (i+1)
  have crit:=signed_strip (j:=((i+1:ℕ):ℤ)) (Q:=(2:ℤ)^n) (t:=2*(n:ℤ)+3) vp L R
  let lower:=fanNeighbor b v (2*n+3)
  let upper:=fanNeighbor d v (2*n+3)
  apply Iff.trans (b:=lower.1*2^n<(i+1)*lower.2 ∧ (i+1)*upper.2<upper.1*2^n)
    ⟨fun w=>w.2.2.2.2,fun w=>⟨fit,cop,lo,hi,w⟩⟩
  dsimp only [lower,upper,fanNeighbor,b,v,d]
  unfold fanResidual den
  dsimp only [b,v,d] at crit
  exact_mod_cast crit
theorem small_residual_suffices {n j:ℕ} (sz:j<2^n)
    (cop:(2*j+1).Coprime (2^(n+1))) (lo:5*2^(n+1)<12*(2*j+1)) (hi:7*(2*j+1)<3*2^(n+1))
    (small:(2*((n+1:ℕ):ℤ)+4)*(den (n+1) (2*j+1):ℤ)*|fanResidual (n+1) (2*j)|<(2:ℤ)^(n+1)):
    dyadicFanTest (n+1) (2*j):=by
  have fit:2*j+1<2^(n+1):=by rw [pow_succ];omega
  obtain ⟨_,l,r⟩:=birth_neighbors sz (q:=den (n+1) (2*j+1)) rfl
  have bound {d:ℕ} (cap:d≤den (n+1) (2*j+1)):
      |((d:ℤ)+(2*((n+1:ℕ):ℤ)+3)*den (n+1) (2*j+1))*fanResidual (n+1) (2*j)|<(2:ℤ)^(n+1):=by
    have h:(d:ℤ)≤den (n+1) (2*j+1):=by exact_mod_cast cap
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤(d:ℤ)+(2*((n+1:ℕ):ℤ)+3)*den (n+1) (2*j+1))]
    apply lt_of_le_of_lt _ small
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  exact (signed_fan_iff fit cop lo hi).mpr ⟨(abs_lt.mp (bound l)).1,(abs_lt.mp (bound r)).2⟩
end MinkowskiSeparation.MixedGrowth

-- BirthSuccessiveCriterion
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth CenterGrowth
theorem birth_gives_cubic_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {m j : ℕ} (fit : j<2^m)
    (low : 5*2^(m+1)<12*(2*j+1)) (high : 7*(2*j+1)<3*2^(m+1))
    (small : (2*((m+1:ℕ):ℤ)+4)*(den (m+1) (2*j+1):ℤ)*|fanResidual (m+1) (2*j)| < (2:ℤ)^(m+1)) :
    let y:=((2*j+1:ℕ):ℝ)/2^(m+1)
    |f y-y|<1/(8*((2:ℝ)^(m+1))^3) := by
  have cop: (2*j+1).Coprime (2^(m+1)) := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right _
  have fan:=small_residual_suffices fit cop low high small
  have code:=fan.2.2.2.2
  have cap:2*j+1<2^(m+1):=by rw [pow_succ];omega
  have ff:=(dyadic_fan_gap hf (n:=m+1) (i:=2*j) cap).mpr code
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using ff
end MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Stern
namespace SuccessiveBirthRow
def V:ℕ→ℕ→ℕ×ℕ:=Nat.rec (motive:=fun _=>ℕ→ℕ×ℕ) (fun i=>if i=0 then (0,1) else (1,1)) (fun _ prev i=>if i%2=0 then prev (i/2) else ((prev (i/2)).1+(prev (i/2+1)).1,(prev (i/2)).2+(prev (i/2+1)).2))
theorem row_eq (n t:ℕ): V n t=vertex n t:=by
  induction n generalizing t with
  | zero=>rfl
  | succ n ih=>
    change (if t%2=0 then V n (t/2) else ((V n (t/2)).1+(V n (t/2+1)).1,(V n (t/2)).2+(V n (t/2+1)).2))=_
    rw [vertex,ih,ih]
    rfl
end SuccessiveBirthRow
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f hf m j
  dsimp only
  intro fit lo hi small
  apply birth_gives_cubic_step hf fit lo hi
  change (2*((m+1:ℕ):ℤ)+4)*(SuccessiveBirthRow.V (m+1) (2*j+1)).2*|((2*j+1:ℕ):ℤ)*(SuccessiveBirthRow.V (m+1) (2*j+1)).2-(2:ℤ)^(m+1)*(SuccessiveBirthRow.V (m+1) (2*j+1)).1| < (2:ℤ)^(m+1) at small
  simp only [SuccessiveBirthRow.row_eq] at small
  exact small
